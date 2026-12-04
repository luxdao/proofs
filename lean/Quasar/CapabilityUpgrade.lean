import Init

/-!
An epoch policy upgrade for Quasar finality. The epoch and the upgrade
schedule come from finalized verifier state. Evidence predicates represent
successful verification against that checkpoint and its validator set.

Maps to `lux.network/consensus/protocol/quasar/consensus_cert.go` for required
evidence and `cert_policy_table.go` for Strict Quasar and Polaris Max.
The finalized upgrade schedule is a model for activation. This file proves
only list/policy arithmetic. It is not evidence that Magnetar's threshold
construction, proof track, or a Polaris Max deployment is finished.
-/
namespace Quasar.CapabilityUpgrade

inductive Leg where
  | beam | pulsar | corona | magnetar
  deriving DecidableEq

structure Policy where
  id : Nat
  requiredLegs : List Leg

structure Upgrade where
  activationEpoch : Nat
  previous : Policy
  next : Policy
  freshID : previous.id ≠ next.id
  preservesLegs : ∀ leg, leg ∈ previous.requiredLegs → leg ∈ next.requiredLegs

def Upgrade.policyAt (upgrade : Upgrade) (epoch : Nat) : Policy :=
  if upgrade.activationEpoch ≤ epoch then upgrade.next else upgrade.previous

def Accepts (upgrade : Upgrade) (epoch claimedPolicyID : Nat)
    (verifies : Leg → Prop) : Prop :=
  claimedPolicyID = (upgrade.policyAt epoch).id ∧
    ∀ leg, leg ∈ (upgrade.policyAt epoch).requiredLegs → verifies leg

theorem preActivationAcceptsPrevious (upgrade : Upgrade) (epoch : Nat)
    (verifies : Leg → Prop) (before : epoch < upgrade.activationEpoch) :
    Accepts upgrade epoch upgrade.previous.id verifies ↔
      ∀ leg, leg ∈ upgrade.previous.requiredLegs → verifies leg := by
  simp [Accepts, Upgrade.policyAt, Nat.not_le_of_lt before]

theorem postActivationRejectsPreviousID (upgrade : Upgrade) (epoch : Nat)
    (verifies : Leg → Prop) (active : upgrade.activationEpoch ≤ epoch) :
    ¬Accepts upgrade epoch upgrade.previous.id verifies := by
  intro accepted
  apply upgrade.freshID
  simpa [Upgrade.policyAt, active] using accepted.1

theorem postActivationPreservesChecks (upgrade : Upgrade) (epoch claimedPolicyID : Nat)
    (verifies : Leg → Prop) (active : upgrade.activationEpoch ≤ epoch)
    (accepted : Accepts upgrade epoch claimedPolicyID verifies)
    (leg : Leg) (previouslyRequired : leg ∈ upgrade.previous.requiredLegs) :
    verifies leg := by
  apply accepted.2
  simpa [Upgrade.policyAt, active] using upgrade.preservesLegs leg previouslyRequired

theorem laterAcceptancePreservesEarlierChecks (upgrade : Upgrade)
    (earlier later claimedPolicyID : Nat) (verifies : Leg → Prop)
    (ordered : earlier ≤ later)
    (accepted : Accepts upgrade later claimedPolicyID verifies)
    (leg : Leg) (required : leg ∈ (upgrade.policyAt earlier).requiredLegs) :
    verifies leg := by
  by_cases earlierActive : upgrade.activationEpoch ≤ earlier
  · apply accepted.2
    have laterActive := Nat.le_trans earlierActive ordered
    simpa [Upgrade.policyAt, earlierActive, laterActive] using required
  · by_cases laterActive : upgrade.activationEpoch ≤ later
    · exact postActivationPreservesChecks upgrade later claimedPolicyID verifies
        laterActive accepted leg (by simpa [Upgrade.policyAt, earlierActive] using required)
    · apply accepted.2
      simpa [Upgrade.policyAt, earlierActive, laterActive] using required

/-- Abstract policy example only: a `magnetar` constructor is added to the
    required-leg list. No implementation readiness is asserted. -/
def strictToPolarisMax (epoch strictID polarisID : Nat) (freshID : strictID ≠ polarisID) :
    Upgrade where
  activationEpoch := epoch
  previous := ⟨strictID, [.beam, .pulsar, .corona]⟩
  next := ⟨polarisID, [.beam, .pulsar, .corona, .magnetar]⟩
  freshID := freshID
  preservesLegs := fun _ required => List.mem_append_left [Leg.magnetar] required

/-- At and after the activation epoch, evidence for the other three legs
    cannot compensate for missing or invalid Magnetar evidence. -/
theorem postActivationRequiresMagnetar (activation epoch strictID polarisID claimedPolicyID : Nat)
    (freshID : strictID ≠ polarisID) (active : activation ≤ epoch)
    (verifies : Leg → Prop) (accepted :
      Accepts (strictToPolarisMax activation strictID polarisID freshID)
        epoch claimedPolicyID verifies) :
    verifies .magnetar := by
  apply accepted.2
  simp [Upgrade.policyAt, strictToPolarisMax, active]

end Quasar.CapabilityUpgrade
