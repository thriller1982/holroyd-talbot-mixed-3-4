module

public import Mixed.Model
public import Paired.Bound

@[expose] public section

namespace Mixed
open PairSeat

/-- A common set of labels for the two centre states. Every three-edge arm
gives a pair and every two-edge arm gives a single Boolean label. -/
structure Projected (n h : Nat) where
  paired : PairSeat.Config n
  single : Fin h → Bool

namespace Projected

def Valid (P : Projected n h) : Prop := PairSeat.Pure P.paired

noncomputable def card (P : Projected n h) : Nat :=
  PairSeat.seats P.paired + count (indices h) (fun i => P.single i = true)

noncomputable def doubles (P : Projected n h) : Nat :=
  PairSeat.Profile P.paired .double

def Meets (P Q : Projected n h) : Prop :=
  P.paired.EndpointMeets Q.paired ∨ ∃ i, P.single i = true ∧ Q.single i = true

def listing (n h : Nat) : Listing (Projected n h) :=
  ((PairSeat.Config.listing n).prod (Listing.bool.functions h)).image
    (fun p => ⟨p.1,p.2⟩) (fun p => (p.paired,p.single))
    (fun _ => rfl) (fun _ => rfl)

theorem eq_of_data {P Q : Projected n h} (hp : P.paired = Q.paired)
    (hs : ∀ i, P.single i = Q.single i) : P = Q := by
  cases P; cases Q; cases hp; cases funext hs; rfl

end Projected

def projectArm (root : Bool) : Arm → PairSeat.Arm :=
  match root with
  | true => fun s =>
    match s with
    | .b | .bl => .a
    | .c | .ac => .leaf
    | _ => .empty
  | false => fun s =>
    match s with
    | .a | .al => .a
    | .ac => .ends
    | .c => .leaf
    | _ => .empty

def project (A : Config n h 0) : Projected n h :=
  ⟨⟨false, fun i => projectArm A.centre (A.triple i)⟩, fun i => decide (A.short i).hasB⟩

@[simp] theorem projectArm_hasA (root : Bool) (s : Arm) :
    (projectArm root s).hasA ↔ (if root then s.hasB else s.hasA) := by
  cases root <;> cases s <;> rfl

@[simp] theorem projectArm_hasLeaf (root : Bool) (s : Arm) :
    (projectArm root s).hasLeaf ↔ s.hasC := by
  cases root <;> cases s <;> rfl

@[simp] theorem project_single_iff (A : Config n h 0) (i : Fin h) :
    (project A).single i = true ↔ A.Has (.s2 i) := by simp [project, Config.Has]

@[simp] theorem project_leaf_iff (A : Config n h 0) (j : Fin n) :
    (project A).paired.Has (.leaf j) ↔ A.Has (.t3 j) :=
  projectArm_hasLeaf _ _

theorem project_pure (A : Config n h 0) : PairSeat.Pure (project A).paired := by
  refine ⟨rfl, ?_⟩
  apply count_zero
  intro i _ h
  change (projectArm A.centre (A.triple i)).shape = .middle at h
  cases hc : A.centre <;> cases ha : A.triple i <;>
    simp [hc,ha,projectArm,PairSeat.Arm.shape] at h

theorem project_valid (A : Config n h 0) : (project A).Valid := project_pure A

theorem project_card_le (A : Config n h 0) : (project A).card ≤ A.rank := by
  unfold Projected.card
  rw [← PairSeat.pure_rank (project_pure A)]
  change 0 + total (indices n) (fun i => (projectArm A.centre (A.triple i)).size) + _ ≤ _
  rw [Nat.zero_add]
  have ht : total (indices n) (fun i => (projectArm A.centre (A.triple i)).size) ≤
      total (indices n) (fun i => (A.triple i).size) := by
    apply total_mono
    intro i _
    cases hc : A.centre <;> cases ha : A.triple i <;>
      simp [hc,ha,projectArm,PairSeat.Arm.size,Arm.size]
  have hs : count (indices h) (fun i => (project A).single i = true) ≤
      total (indices h) (fun i => (A.short i).size) := by
    apply total_mono
    intro i _
    classical
    cases he : A.short i <;> simp [project,he,Arm.hasB,Arm.size,indicator]
  unfold Config.rank
  omega

end Mixed
