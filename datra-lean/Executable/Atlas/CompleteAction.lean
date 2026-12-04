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

private def primitiveAction {A B : Atlas} : Morphism A B → Option (PrimitiveAtlasMorphism A B)
  | .primitive action => some action
  | .identity => none
  | .composite _ _ => none

private theorem primitiveAction_agrees {A B : Atlas} (morphism : Morphism A B)
    (action : PrimitiveAtlasMorphism A B) (found : primitiveAction morphism = some action) :
    morphism = .primitive action := by
  cases morphism <;> simp_all [primitiveAction]

def primitiveCompletePacket (morphism : Morphism X.toAtlas Y.toAtlas) : Option (CompleteAction X Y) :=
  (primitiveAction morphism).map fun action => completeAction (.primitive action)

theorem primitiveCompletePacket_agrees (morphism : Morphism X.toAtlas Y.toAtlas)
    (packet : CompleteAction X Y) (found : primitiveCompletePacket morphism = some packet) :
    packet = completeAction morphism := by
  obtain ⟨action, chosen, same⟩ := Option.map_eq_some_iff.mp found
  rw [primitiveAction_agrees morphism action chosen]
  exact same.symm

-- ALIGN: ATLAS-COMPLETE-ACTION-PACKET-IMAGE.
def completeActionImage (packet : CompleteAction X Y) (source : X.toAtlas.Element) :
    AcceptedImage X Y source := actionAcceptedImage packet.action source

-- ALIGN: ATLAS-COMPLETE-ACTION-PACKET-ELIMINATION.
def withCompleteAction {Result : Sort*} (packet : CompleteAction X Y)
    (useAction : (action : PrimitiveAtlasMorphism X.toAtlas Y.toAtlas) →
      (∀ source, normalizedObject action.object source = packet.morphism.mapObject source) →
      (∀ source, actionAcceptedImage action source = completeActionImage packet source) → Result) : Result :=
  useAction packet.action packet.objects (fun _ => rfl)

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

theorem withDataAction_retains {Result : Sort*} (morphism : Morphism X.toAtlas Y.toAtlas)
    (useAction : (action : PrimitiveAtlasMorphism X.toAtlas Y.toAtlas) →
      (∀ source, normalizedObject action.object source = morphism.mapObject source) →
      (∀ source, actionAcceptedImage action source = morphism.acceptedImage source) → Result) :
    withDataAction morphism useAction =
      useAction morphism.action morphism.action_object (accepted_normalized_action_image morphism) := rfl

end Datra.Executable.Atlas.Morphism
