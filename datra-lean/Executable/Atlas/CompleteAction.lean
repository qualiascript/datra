import Executable.Atlas.Morphism

namespace Datra.Executable.Atlas.Morphism

variable {SourceOwner TargetOwner : Type}

/-- Keep the action chosen for the entire morphism, including its original owners
and the certificate connecting its normalized objects to that morphism. -/
structure CompleteAction (X : AtlasAllocation SourceOwner) (Y : AtlasAllocation TargetOwner) where
  morphism : Morphism X.toAtlas Y.toAtlas
  action : PrimitiveAtlasMorphism X.toAtlas Y.toAtlas
  objects : ∀ source, normalizedObject action.object source = morphism.mapObject source

variable {X : AtlasAllocation SourceOwner} {Y : AtlasAllocation TargetOwner}

-- ALIGN: ATLAS-COMPLETE-ACTION-PACKET.
def completeAction (morphism : Morphism X.toAtlas Y.toAtlas) : CompleteAction X Y :=
  ⟨morphism, morphism.action, morphism.action_object⟩

-- ALIGN: ATLAS-COMPLETE-PACKET-COMPOSITION.
def composeCompleteActions {MiddleOwner : Type} {M : AtlasAllocation MiddleOwner}
    (second : CompleteAction M Y) (first : CompleteAction X M) : CompleteAction X Y where
  morphism := .composite second.morphism first.morphism
  action := PrimitiveAtlasMorphism.comp second.action first.action
  objects source := by
    change normalizedObject (PrimitiveAtlasMorphism.comp second.action first.action).object source =
      second.morphism.mapObject (first.morphism.mapObject source)
    rw [PrimitiveAtlasMorphism.comp_elements, first.objects, second.objects]

-- ALIGN: ATLAS-COMPLETE-COMPOSITE-ACTIONS.
theorem completeCompositeActions {MiddleOwner : Type} {M : AtlasAllocation MiddleOwner}
    (second : Morphism M.toAtlas Y.toAtlas) (first : Morphism X.toAtlas M.toAtlas) :
    completeAction (.composite second first) =
      composeCompleteActions (completeAction second) (completeAction first) := rfl

-- ALIGN: ATLAS-COMPLETE-ACTION-PACKET-IMAGE.
def completeActionImage (packet : CompleteAction X Y) (source : X.toAtlas.Element) :
    AcceptedImage X Y source := actionAcceptedImage packet.action source

-- ALIGN: ATLAS-COMPLETE-ACTION-PACKET-ELIMINATION.
def withCompleteAction {Result : Sort*} (packet : CompleteAction X Y)
    (useAction : (action : PrimitiveAtlasMorphism X.toAtlas Y.toAtlas) →
      (∀ source, normalizedObject action.object source = packet.morphism.mapObject source) →
      (∀ source, actionAcceptedImage action source = completeActionImage packet source) → Result) : Result :=
  useAction packet.action packet.objects (fun _ => rfl)

-- ALIGN: ATLAS-COMPLETE-COMPOSITE-ELIMINATION.
def withCompleteCompositeActions {MiddleOwner : Type} {M : AtlasAllocation MiddleOwner}
    {Result : Sort*} (second : CompleteAction M Y) (first : CompleteAction X M)
    (useActions : (secondAction : PrimitiveAtlasMorphism M.toAtlas Y.toAtlas) →
      (firstAction : PrimitiveAtlasMorphism X.toAtlas M.toAtlas) →
      (∀ source, actionAcceptedImage secondAction source = completeActionImage second source) →
      (∀ source, actionAcceptedImage firstAction source = completeActionImage first source) →
      (∀ source, actionAcceptedImage (PrimitiveAtlasMorphism.comp secondAction firstAction) source =
        completeActionImage (composeCompleteActions second first) source) → Result) : Result :=
  useActions second.action first.action (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

-- ALIGN: ATLAS-COMPLETE-PRIMITIVE-IMAGE.
theorem completePrimitiveImage (action : PrimitiveAtlasMorphism X.toAtlas Y.toAtlas)
    (source : X.toAtlas.Element) :
    completeActionImage (completeAction (.primitive action)) source = actionAcceptedImage action source := rfl

/-- This identifies the entire dependent insertion, so inverse failures and
successes are preserved along with the mapped occurrence and forward value. -/
-- ALIGN: ATLAS-MATERIALIZED-COMPLETE-PACKET.
theorem completeActionImage_interpretation (morphism : Morphism X.toAtlas Y.toAtlas)
    (source : X.toAtlas.Element) :
    completeActionImage (completeAction morphism) source = morphism.acceptedImage source :=
  accepted_normalized_action_image morphism source

-- ALIGN: ATLAS-NORMALIZED-DATA-IMAGE.
theorem normalizedDataImage (action : PrimitiveAtlasMorphism X.toAtlas Y.toAtlas)
    (source : X.toAtlas.Element) :
    actionAcceptedImage action.normalized source = actionAcceptedImage action source :=
  (primitive_acceptedImage action.normalized source).symm

-- ALIGN: ATLAS-COMPLETE-DATA-ACTION-ELIMINATION.
def withDataAction {Result : Sort*} (morphism : Morphism X.toAtlas Y.toAtlas)
    (useAction : (action : PrimitiveAtlasMorphism X.toAtlas Y.toAtlas) →
      (∀ source, normalizedObject action.object source = morphism.mapObject source) →
      (∀ source, actionAcceptedImage action source = morphism.acceptedImage source) → Result) : Result :=
  withCompleteAction (completeAction morphism) fun action objects images =>
    useAction action objects fun source => (images source).trans (completeActionImage_interpretation morphism source)

-- ALIGN: ATLAS-COMPOSITE-DATA-ACTION-ELIMINATION.
def withCompositeDataActions {MiddleOwner : Type} {M : AtlasAllocation MiddleOwner}
    {Result : Sort*} (second : Morphism M.toAtlas Y.toAtlas) (first : Morphism X.toAtlas M.toAtlas)
    (useActions : (secondAction : PrimitiveAtlasMorphism M.toAtlas Y.toAtlas) →
      (firstAction : PrimitiveAtlasMorphism X.toAtlas M.toAtlas) →
      (∀ source, actionAcceptedImage secondAction source = second.acceptedImage source) →
      (∀ source, actionAcceptedImage firstAction source = first.acceptedImage source) →
      (∀ source, actionAcceptedImage (PrimitiveAtlasMorphism.comp secondAction firstAction) source =
        acceptedImage (.composite second first) source) → Result) : Result :=
  withCompleteCompositeActions (completeAction second) (completeAction first)
    fun secondAction firstAction secondImages firstImages compositeImages =>
      useActions secondAction firstAction
        (fun source => (secondImages source).trans (completeActionImage_interpretation second source))
        (fun source => (firstImages source).trans (completeActionImage_interpretation first source))
        (fun source => (compositeImages source).trans (by
          rw [← completeCompositeActions]
          exact completeActionImage_interpretation (.composite second first) source))

/-- The identity node retains the same allocated owner and entire insertion,
including its inverse, as that owner's identity action. -/
theorem identityDataImage (morphism : Morphism X.toAtlas X.toAtlas)
    (identity : morphism.isIdentity = true) (source : X.toAtlas.Element) :
    morphism.acceptedImage source = actionAcceptedImage (PrimitiveAtlasMorphism.identity X.toAtlas) source := by
  cases morphism <;> simp_all [Morphism.isIdentity]
  exact (accepted_normalized_action_image (.identity : Morphism X.toAtlas X.toAtlas) source).symm

-- ALIGN: ATLAS-IDENTITY-DATA-ACTION-ELIMINATION.
def withIdentityDataAction {Result : Sort*} (morphism : Morphism X.toAtlas X.toAtlas)
    (identity : morphism.isIdentity = true)
    (useOwner : (owner : AtlasAllocation SourceOwner) → owner = X →
      (∀ source, morphism.acceptedImage source =
        actionAcceptedImage (PrimitiveAtlasMorphism.identity X.toAtlas) source) → Result) : Result :=
  useOwner X rfl (identityDataImage morphism identity)

theorem withDataAction_retains {Result : Sort*} (morphism : Morphism X.toAtlas Y.toAtlas)
    (useAction : (action : PrimitiveAtlasMorphism X.toAtlas Y.toAtlas) →
      (∀ source, normalizedObject action.object source = morphism.mapObject source) →
      (∀ source, actionAcceptedImage action source = morphism.acceptedImage source) → Result) :
    withDataAction morphism useAction =
      useAction morphism.action morphism.action_object (accepted_normalized_action_image morphism) := rfl

end Datra.Executable.Atlas.Morphism
