# datra-haskell

The Haskell implementation of Datra. The supported distribution is the
`datra-haskell:prod` Docker image.

For a worked example of how Datra represents and combines structured data,
see [Reading Datra's atlases](docs/atlas-guide.md).

## Install the release image

You need Docker and curl, but not a Haskell toolchain:

```sh
mkdir -p dist
curl --fail --location \
  https://github.com/qualiascript/datra/releases/latest/download/datra-prod.tar.gz \
  --output dist/datra-prod.tar.gz && \
  sudo docker image load --input dist/datra-prod.tar.gz
```

This installs the image as `datra-haskell:prod`. Omit `sudo` when your account
can access Docker directly.

## Build the images from source

From this directory:

```sh
make docker-images
```

This creates:

- `datra-haskell:prod`, the small runtime image
- `datra-haskell:development`, the image containing GHC, Cabal, Z3, and the
  source tree

Build just one with `make docker-prod` or `make docker-development`.

## Run Datra

```sh
docker run --rm datra-haskell:prod build \
  --source 'factorial := fun {n? : Int} -> Int do
  yield if n = 0 then 1 else n * this (n - 1)
yield factorial 5 = 120' \
  --ast-output /dev/null \
  --output -
```

Expected output:

```text
true
```

To work with files, mount a directory at `/data`:

```sh
docker run --rm \
  --user "$(id -u):$(id -g)" \
  --volume "$PWD/resources:/data:Z" \
  datra-haskell:prod build \
  --input input.datra \
  --ast-output output.datra.ast \
  --output output.datra
```

Pass `--qualified-std` to `build`, `ast`, or `interpret` to expose only the
qualified `Std` module, without opening its names or syntax. For example:

```sh
docker run --rm datra-haskell:prod build --qualified-std \
  --source 'yield Std' --ast-output /dev/null --output -
```

Use the `ast` command to generate canonical AST notation and `interpret` to
evaluate an existing AST file. Pass `-` as an input or output path for standard
input or standard output.

## License

Licensed under the [Datra Source-Available License](LICENSE) (based on
[MITNC-1.0](https://github.com/the-shop/mitnc)), which grants MIT-style
permissions except to the excluded organizations listed in [LICENSE](LICENSE).
Distributions and derivative works must preserve the license terms and
attribution in [LICENSE](LICENSE) and [NOTICE](NOTICE).
