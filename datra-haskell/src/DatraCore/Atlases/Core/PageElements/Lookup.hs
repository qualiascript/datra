-- | The exact domain of native page lookup, including the padded tail.
-- Keep the trace and its bound together without exposing the constructors.
module PageElements.Lookup
  ( folioTraceLookup, traceLookupPresent, folioPageOrderType, folioTraceLookupBounded ) where

import PageElements.Internal
  ( folioTraceLookup, traceLookupPresent, folioPageOrderType, folioTraceLookupBounded )
