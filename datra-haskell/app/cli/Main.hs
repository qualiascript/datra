module Main (main) where

import Control.Monad.Trans.Class (lift)
import Control.Monad.Trans.Reader (ReaderT (..), asks)
import Data.Bifunctor qualified as Bifunctor
import Data.Char (toLower)
import DatraLanguage.AST (Expression)
import DatraLanguage.ConcreteSyntax (sourceLineFeed)
import DatraLanguage.Diagnostics (DatraError, Located (locatedValue), withoutSourceSpan)
import DatraLanguage.Diagnostics.Application (CommandLineOptionFailure (..))
import DatraLanguage.Diagnostics.Localization
  ( Locale (English, Romanian)
  , LocalizedDiagnostic
  , renderDatraError
  )
import DatraLanguage.Pretty (renderExpression)
import DatraTypes (InterpretedValue, InterpretingError)
import DatraTypes.Scope (Scope)
import Evaluation.Module (installPreparedModules)
import Evaluation.Scope.Presentation (canonicalValueTextInScope)
import Interpreting.Rewrite
  ( RewrittenSource
  , parseDatraAstSource
  , parseDatraRawSource
  , rewriteParsedSourceInScope
  , rewrittenLocatedExpression
  )
import Interpreting.Source (StandardLibraryVisibility (..))
import ModuleInputs (loadRequestedModules)
import Options.Applicative
import Runtime (evaluateLocatedInScope, executeLocatedInScope)
import StandardLibrary (standardLibraryScope)
import System.Exit (die)
import System.FilePath ((</>), takeDirectory)
import System.IO (readFile')

data CommonOptions = CommonOptions
  { commonInput :: !Input
  , commonModules :: ![FilePath]
  , commonLocale :: !Locale
  , commonStdVisibility :: !StandardLibraryVisibility
  }

data CommandAction
  = BuildAction !FilePath !FilePath
  | EvaluateAction !FilePath
  | GenerateAstAction !FilePath
  | InterpretAstAction !FilePath

data Command = Command !CommonOptions !CommandAction

data Input
  = InputFile FilePath
  | InlineInput String

data CliContext = CliContext
  { cliLocale :: !Locale
  , cliErrorPath :: !FilePath
  }

newtype CliM a = CliM (ReaderT CliContext IO a)
  deriving (Functor, Applicative, Monad)

runCliM :: Locale -> FilePath -> CliM a -> IO a
runCliM locale errorPath (CliM act) =
  runReaderT act (CliContext locale errorPath)

liftCliIO :: IO a -> CliM a
liftCliIO = CliM . lift

defaultSourcePath :: FilePath
defaultSourcePath = "input.datra"

defaultAstPath :: FilePath
defaultAstPath = "output.datra.ast"

defaultOutputPath :: FilePath
defaultOutputPath = "output.datra"

defaultErrorFileName :: FilePath
defaultErrorFileName = "output.datra.error"

main :: IO ()
main = runCommand =<< customExecParser parserPreferences commandInfo

parserPreferences :: ParserPrefs
parserPreferences = prefs showHelpOnError

commandInfo :: ParserInfo Command
commandInfo =
  info
    (helper <*> commandParser)
    ( fullDesc
        <> header "datra-haskell - parse and interpret Datra"
        <> progDesc
          ( "With no subcommand, parse input.datra and write "
              <> "output.datra.ast and output.datra"
          )
    )

commandParser :: Parser Command
commandParser = commandSubparser <|> buildParser

commandSubparser :: Parser Command
commandSubparser =
  hsubparser
    ( command "ast"
        (info generateAstParser
          (progDesc "Parse Datra source and emit only its canonical AST"))
        <> command "interpret"
          (info interpretAstParser
            (progDesc "Interpret canonical Datra AST notation directly"))
        <> command "build"
          (info buildParser
            (progDesc "Generate the AST and interpret the Datra source"))
        <> command "eval"
          (info evaluateParser
            (progDesc "Evaluate Datra source without executing a block"))
    )

commonOptionsParser :: Parser Input -> Parser CommonOptions
commonOptionsParser inputParser =
  CommonOptions
    <$> inputParser
    <*> moduleOptions
    <*> localeOption
    <*> standardLibraryOption

buildParser :: Parser Command
buildParser =
  Command
    <$> commonOptionsParser (sourceInputParser defaultSourcePath)
    <*> (BuildAction
          <$> outputPathOption
            "ast-output"
            Nothing
            defaultAstPath
            "FILE"
            "Write the canonical AST to FILE; use - for stdout"
          <*> outputPathOption
            "output"
            (Just 'o')
            defaultOutputPath
            "FILE"
            "Write the interpreted value to FILE; use - for stdout")

evaluateParser :: Parser Command
evaluateParser =
  Command
    <$> commonOptionsParser (sourceInputParser defaultSourcePath)
    <*> (EvaluateAction
          <$> outputPathOption
            "output"
            (Just 'o')
            defaultOutputPath
            "FILE"
            "Write the evaluated value to FILE; use - for stdout")

generateAstParser :: Parser Command
generateAstParser =
  Command
    <$> commonOptionsParser (sourceInputParser defaultSourcePath)
    <*> (GenerateAstAction
          <$> outputPathOption
            "output"
            (Just 'o')
            defaultAstPath
            "FILE"
            "Write the canonical AST to FILE; use - for stdout")

interpretAstParser :: Parser Command
interpretAstParser =
  Command
    <$> commonOptionsParser (astInputParser defaultAstPath)
    <*> (InterpretAstAction
          <$> outputPathOption
            "output"
            (Just 'o')
            defaultOutputPath
            "FILE"
            "Write the interpreted value to FILE; use - for stdout")

standardLibraryOption :: Parser StandardLibraryVisibility
standardLibraryOption =
  flag' NoStandardLibrary
    ( long "no-std"
        <> help "Do not provide Std to the root program"
    )
  <|> flag AllStandardLibrary QualifiedStandardLibrary
      ( long "qualified-std"
          <> help "Expose Std without opening its names or syntax"
      )

moduleOptions :: Parser [FilePath]
moduleOptions = many (strOption
  ( long "module"
      <> metavar "MODULE"
      <> help "Provide MODULE as a qualified module; may be repeated"
  ))

sourceInputParser :: FilePath -> Parser Input
sourceInputParser defaultPath =
  InlineInput
    <$> strOption
      ( long "source"
          <> metavar "DATRA"
          <> help "Read Datra source directly from this argument"
      )
    <|> fileInputParser defaultPath "Datra source"

astInputParser :: FilePath -> Parser Input
astInputParser defaultPath =
  InlineInput
    <$> strOption
      ( long "ast"
          <> metavar "AST"
          <> help "Read canonical Datra AST notation from this argument"
      )
    <|> fileInputParser defaultPath "canonical Datra AST"

fileInputParser :: FilePath -> String -> Parser Input
fileInputParser defaultPath inputDescription =
  InputFile
    <$> strOption
      ( long "input"
          <> short 'i'
          <> metavar "FILE"
          <> value defaultPath
          <> showDefault
          <> help ("Read " <> inputDescription <> " from FILE; use - for stdin")
      )

outputPathOption
  :: String
  -> Maybe Char
  -> FilePath
  -> String
  -> String
  -> Parser FilePath
outputPathOption longName shortName defaultPath meta description =
  strOption
    ( long longName
        <> foldMap short shortName
        <> metavar meta
        <> value defaultPath
        <> showDefault
        <> help description
    )

localeOption :: Parser Locale
localeOption =
  option localeReader
    ( long "locale"
        <> metavar "LOCALE"
        <> value English
        <> showDefaultWith localeName
        <> help "Diagnostic locale: english or romanian"
    )

localeReader :: ReadM Locale
localeReader = eitherReader $ \localeText ->
  Bifunctor.first renderCommandLineOptionFailure
    (parseLocaleOption localeText)

parseLocaleOption
  :: String
  -> Either CommandLineOptionFailure Locale
parseLocaleOption localeText =
  case map toLower localeText of
    "en" -> Right English
    "english" -> Right English
    "ro" -> Right Romanian
    "romana" -> Right Romanian
    "romanian" -> Right Romanian
    _ -> Left (UnsupportedDiagnosticLocale localeText)

localeName :: Locale -> String
localeName English = "english"
localeName Romanian = "romanian"

renderCommandLineOptionFailure :: CommandLineOptionFailure -> String
renderCommandLineOptionFailure =
  renderDatraError English . withoutSourceSpan

actionOutputPaths :: CommandAction -> [FilePath]
actionOutputPaths act = case act of
  BuildAction astPath outputPath -> [outputPath, astPath]
  EvaluateAction outputPath -> [outputPath]
  GenerateAstAction outputPath -> [outputPath]
  InterpretAstAction outputPath -> [outputPath]

runCommand :: Command -> IO ()
runCommand (Command opts act) =
  runCliM (commonLocale opts) (errorPathFor (commonInput opts) (actionOutputPaths act)) $
    case act of
      BuildAction astPath outputPath -> do
        (scope, rewritten) <- prepareSource opts
        liftCliIO (writeOutput astPath (renderExpression (locatedValue (rewrittenLocatedExpression rewritten))))
        writeEvaluatedValue executeLocatedInScope scope outputPath rewritten
      EvaluateAction outputPath -> do
        (scope, rewritten) <- prepareSource opts
        writeEvaluatedValue evaluateLocatedInScope scope outputPath rewritten
      GenerateAstAction outputPath -> do
        (_, rewritten) <- prepareSource opts
        liftCliIO (writeOutput outputPath (renderExpression (locatedValue (rewrittenLocatedExpression rewritten))))
      InterpretAstAction outputPath -> do
        (sourceName, source) <- liftCliIO (readInput (commonInput opts))
        rewritten <- diagnosticOrFail (parseDatraAstSource sourceName source)
        scope <- prepareScope opts sourceName
        writeEvaluatedValue executeLocatedInScope scope outputPath rewritten

writeEvaluatedValue
  :: (Scope -> Located Expression -> Either (DatraError InterpretingError) InterpretedValue)
  -> Scope
  -> FilePath
  -> RewrittenSource
  -> CliM ()
writeEvaluatedValue run scope outputPath rewritten = do
  evaluated <- locatedDiagnosticOrFail (run scope (rewrittenLocatedExpression rewritten))
  rendered <- diagnosticOrFail (canonicalValueTextInScope scope evaluated)
  liftCliIO (writeOutput outputPath rendered)

prepareSource :: CommonOptions -> CliM (Scope, RewrittenSource)
prepareSource opts = do
  (sourceName, source) <- liftCliIO (readInput (commonInput opts))
  let parse = diagnosticOrFail (parseDatraRawSource sourceName source)
      prepare = prepareScope opts sourceName
  (scope, raw) <- case commonModules opts of
    [] -> do
      raw <- parse
      scope <- prepare
      pure (scope, raw)
    _ -> (,) <$> prepare <*> parse
  rewritten <- diagnosticOrFail (rewriteParsedSourceInScope scope raw)
  pure (scope, rewritten)

prepareScope :: CommonOptions -> FilePath -> CliM Scope
prepareScope opts sourceName = do
  base <- liftCliIO (standardLibraryScope (commonStdVisibility opts)) >>= diagnosticOrFail
  modules <- liftCliIO (loadRequestedModules base sourceName (commonModules opts)) >>= diagnosticOrFail
  pure (installPreparedModules modules base)

errorPathFor :: Input -> [FilePath] -> FilePath
errorPathFor input outputPaths =
  takeDirectory companionPath </> defaultErrorFileName
  where
    companionPath =
      case filter (\path -> path /= "-" && path /= "/dev/null") outputPaths of
        outputPath : _ -> outputPath
        [] ->
          case input of
            InputFile path | path /= "-" -> path
            _ -> defaultOutputPath

diagnosticOrFail :: LocalizedDiagnostic failure => Either failure value -> CliM value
diagnosticOrFail = locatedDiagnosticOrFail . Bifunctor.first withoutSourceSpan

locatedDiagnosticOrFail
  :: LocalizedDiagnostic failure
  => Either (DatraError failure) value
  -> CliM value
locatedDiagnosticOrFail result = case result of
  Right val -> pure val
  Left err -> do
    locale <- CliM (asks cliLocale)
    errorPath <- CliM (asks cliErrorPath)
    liftCliIO (failWithOutput errorPath (renderDatraError locale err))

failWithOutput :: FilePath -> String -> IO value
failWithOutput errorPath rendered = do
  writeOutput errorPath rendered
  die rendered

readInput :: Input -> IO (FilePath, String)
readInput (InlineInput source) = pure ("<command-line>", source)
readInput (InputFile "-") = do
  source <- getContents
  pure ("<stdin>", source)
readInput (InputFile path) = do
  source <- readFile' path
  pure (path, source)

writeOutput :: FilePath -> String -> IO ()
writeOutput "-" rendered = putStrLn rendered
writeOutput path rendered = writeFile path (rendered <> sourceLineFeed)
