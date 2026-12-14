{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}

-- | Observe the complete object image through the action's genuine indices.
module AtlasTransposal.Action.Index (indexedMorphismElementImage) where

import Atlas (AtlasMorphismAction, AtlasObjectEquality (..),
  AtlasObjectAtlasScope, AtlasObjectPaginationScope, AtlasObjectCellData)
import Atlas.Morphism.Index (atlasMorphismActionFor)
import AtlasTransposal.Action (mapTransposalMorphismElement)
import AtlasTransposal.Element (TransposalElementData, AtlasTransposalElement)
import AtlasTransposal.Element.Index (transposalElementIdentity, indexedTransposalElementsEqual)

-- The input travels with the action, so evaluation never combines separately
-- coerced values at different dependent carriers.
{-@ data ObjectApplication m sa ta ss ts sd td so sf to tf = ObjectApplication
      { objectAction :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      , objectInput :: TransposalElementData sa ss sd
      } @-}
data ObjectApplication m sa ta ss ts sd td so sf to tf = ObjectApplication
  { objectAction :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  , objectInput :: TransposalElementData sa ss sd
  }

data ObjectApplicationIdentity where
  ObjectApplicationIdentity :: ObjectApplication m sa ta ss ts sd td so sf to tf
    -> ObjectApplicationIdentity

{-@ reflect objectApplicationIdentity @-}
objectApplicationIdentity :: ObjectApplication m sa ta ss ts sd td so sf to tf
  -> ObjectApplicationIdentity
objectApplicationIdentity = ObjectApplicationIdentity

{-@ reflect objectApplicationImage @-}
objectApplicationImage :: ObjectApplication m sa ta ss ts sd td so sf to tf -> TransposalElementData ta ts td
objectApplicationImage application = mapTransposalMorphismElement (objectAction application) (objectInput application)

{-@ reflect objectIdentityImage @-}
objectIdentityImage (ObjectApplicationIdentity application) = transposalElementIdentity (objectApplicationImage application)

{-@ opaque-reflect transportObjectApplication @-}
{-@ transportObjectApplication :: sourceEquality:AtlasObjectEquality source sa ss sd
      -> targetEquality:AtlasObjectEquality target ta ts td
      -> application:ObjectApplication m sa ta ss ts sd td so sf to tf
      -> {native:ObjectApplication m
           (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
           (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
           (AtlasObjectCellData source) (AtlasObjectCellData target) so sf to tf |
           objectAction native == atlasMorphismActionFor sourceEquality targetEquality (objectAction application)
           && transposalElementIdentity (objectInput native) == transposalElementIdentity (objectInput application)
           && transposalElementIdentity (objectApplicationImage native)
                == transposalElementIdentity (objectApplicationImage application)} @-}
transportObjectApplication :: forall source sa ss sd target ta ts td m so sf to tf.
     AtlasObjectEquality source sa ss sd -> AtlasObjectEquality target ta ts td
  -> ObjectApplication m sa ta ss ts sd td so sf to tf
  -> ObjectApplication m
       (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
       (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
       (AtlasObjectCellData source) (AtlasObjectCellData target) so sf to tf
transportObjectApplication sourceEquality@AtlasObjectEquality targetEquality@AtlasObjectEquality application =
  atlasMorphismActionFor sourceEquality targetEquality (objectAction application) `seq`
  objectIdentityImage (objectApplicationIdentity application) `seq`
    (application :: ObjectApplication m sa ta ss ts sd td so sf to tf)

-- ALIGN: ATLAS-TRANSPOSAL-INDEXED-ACTION-IMAGE.
{-@ indexedMorphismElementImage :: sourceEquality:AtlasObjectEquality source sa ss sd
      -> targetEquality:AtlasObjectEquality target ta ts td
      -> action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> raw:TransposalElementData sa ss sd
      -> indexed:{AtlasTransposalElement source |
           transposalElementIdentity indexed == transposalElementIdentity raw}
      -> {transposalElementIdentity
             (mapTransposalMorphismElement (atlasMorphismActionFor sourceEquality targetEquality action) indexed)
           == transposalElementIdentity (mapTransposalMorphismElement action raw)} @-}
indexedMorphismElementImage :: forall source sa ss sd target ta ts td m so sf to tf.
     AtlasObjectEquality source sa ss sd -> AtlasObjectEquality target ta ts td
  -> AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> TransposalElementData sa ss sd -> AtlasTransposalElement source -> ()
indexedMorphismElementImage sourceEquality targetEquality action raw indexed =
  let application = ObjectApplication action raw
      native = transportObjectApplication sourceEquality targetEquality application
  in indexedTransposalElementsEqual sourceEquality (objectInput native) indexed `seq`
     objectApplicationImage native `seq` objectApplicationImage application `seq` ()
