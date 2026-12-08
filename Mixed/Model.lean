module

public import Paired.Enumeration

@[expose] public section

namespace Mixed
open PairSeat

inductive Arm where
  | empty | a | b | c | leaf | ac | al | bl
  deriving DecidableEq, Repr

inductive Vertex (n h q : Nat) where
  | centre
  | s1 (i : Fin h)
  | s2 (i : Fin h)
  | t1 (i : Fin n)
  | t2 (i : Fin n)
  | t3 (i : Fin n)
  | q1 (i : Fin q)
  | q2 (i : Fin q)
  | q3 (i : Fin q)
  | q4 (i : Fin q)
  deriving DecidableEq, Repr

/-- Edges of arms of length two, three, or four, joined only at the centre. -/
def Edge : Vertex n h q → Vertex n h q → Prop
  | .centre, .s1 _ => True
  | .s1 _, .centre => True
  | .centre, .t1 _ => True
  | .t1 _, .centre => True
  | .centre, .q1 _ => True
  | .q1 _, .centre => True
  | .s1 i, .s2 j => i = j
  | .s2 i, .s1 j => i = j
  | .t1 i, .t2 j => i = j
  | .t2 i, .t1 j => i = j
  | .t2 i, .t3 j => i = j
  | .t3 i, .t2 j => i = j
  | .q1 i, .q2 j => i = j
  | .q2 i, .q1 j => i = j
  | .q2 i, .q3 j => i = j
  | .q3 i, .q2 j => i = j
  | .q3 i, .q4 j => i = j
  | .q4 i, .q3 j => i = j
  | _, _ => False

def Arm.hasA : Arm → Prop
  | .a | .ac | .al => True
  | _ => False

def Arm.hasB : Arm → Prop
  | .b | .bl => True
  | _ => False

def Arm.hasC : Arm → Prop
  | .c | .ac => True
  | _ => False

def Arm.hasLeaf : Arm → Prop
  | .leaf | .al | .bl => True
  | _ => False

instance (s : Arm) : Decidable s.hasA := by cases s <;> unfold Arm.hasA <;> infer_instance
instance (s : Arm) : Decidable s.hasB := by cases s <;> unfold Arm.hasB <;> infer_instance
instance (s : Arm) : Decidable s.hasC := by cases s <;> unfold Arm.hasC <;> infer_instance
instance (s : Arm) : Decidable s.hasLeaf := by cases s <;> unfold Arm.hasLeaf <;> infer_instance

def Arm.size : Arm → Nat
  | .empty => 0
  | .ac | .al | .bl => 2
  | _ => 1

def Arm.leafCount : Arm → Nat
  | .leaf | .al | .bl => 1
  | _ => 0

def Arm.listing : Listing Arm where
  items := [.empty, .a, .b, .c, .leaf, .ac, .al, .bl]
  nodup := by decide
  full := by intro x; cases x <;> decide


structure Config (n h q : Nat) where
  centre : Bool
  short : Fin h → Arm
  triple : Fin n → Arm
  quad : Fin q → Arm

namespace Config

def Has (A : Config n h q) : Vertex n h q → Prop
  | .centre => A.centre = true
  | .s1 i => (A.short i).hasA
  | .s2 i => (A.short i).hasB
  | .t1 i => (A.triple i).hasA
  | .t2 i => (A.triple i).hasB
  | .t3 i => (A.triple i).hasC
  | .q1 i => (A.quad i).hasA
  | .q2 i => (A.quad i).hasB
  | .q3 i => (A.quad i).hasC
  | .q4 i => (A.quad i).hasLeaf

def Independent (A : Config n h q) : Prop :=
  (∀ i, ¬ (A.short i).hasC ∧ ¬ (A.short i).hasLeaf) ∧
  (∀ i, ¬ (A.triple i).hasLeaf) ∧
  (A.centre = true → (∀ i, ¬ (A.short i).hasA) ∧
    (∀ i, ¬ (A.triple i).hasA) ∧ (∀ i, ¬ (A.quad i).hasA))

def rank (A : Config n h q) : Nat :=
  A.centre.toNat + total (indices h) (fun i => (A.short i).size) +
    total (indices n) (fun i => (A.triple i).size) +
    total (indices q) (fun i => (A.quad i).size)

def Meets (A B : Config n h q) : Prop := ∃ v, A.Has v ∧ B.Has v

def setShort (A : Config n h q) (i : Fin h) (state : Arm) : Config n h q :=
  {A with short := fun j => if j = i then state else A.short j}

def setTriple (A : Config n h q) (i : Fin n) (state : Arm) : Config n h q :=
  {A with triple := fun j => if j = i then state else A.triple j}

@[simp] theorem setShort_at (A : Config n h q) (i : Fin h) (state : Arm) :
    (A.setShort i state).short i = state := by simp [setShort]

@[simp] theorem setShort_other (A : Config n h q) (i j : Fin h) (state : Arm) (hji : j ≠ i) :
    (A.setShort i state).short j = A.short j := by simp [setShort, hji]

@[simp] theorem setTriple_at (A : Config n h q) (i : Fin n) (state : Arm) :
    (A.setTriple i state).triple i = state := by simp [setTriple]

@[simp] theorem setTriple_other (A : Config n h q) (i j : Fin n) (state : Arm) (hji : j ≠ i) :
    (A.setTriple i state).triple j = A.triple j := by simp [setTriple, hji]

theorem setShort_rank (A : Config n h q) (i : Fin h) (state : Arm) :
    (A.setShort i state).rank + (A.short i).size = A.rank + state.size := by
  have he := total_replace (f := fun j => ((A.setShort i state).short j).size)
    (g := fun j => (A.short j).size) (nodup_indices h) (mem_indices i)
    (fun j hj => congrArg Arm.size (A.setShort_other i j state hj))
  simp only [setShort_at] at he
  change A.centre.toNat + total (indices h) (fun j => ((A.setShort i state).short j).size) +
       total (indices n) (fun j => (A.triple j).size) + total (indices q) (fun j => (A.quad j).size) +
       (A.short i).size = A.rank + state.size
  unfold rank
  omega

theorem setTriple_rank (A : Config n h q) (i : Fin n) (state : Arm) :
    (A.setTriple i state).rank + (A.triple i).size = A.rank + state.size := by
  have he := total_replace (f := fun j => ((A.setTriple i state).triple j).size)
    (g := fun j => (A.triple j).size) (nodup_indices n) (mem_indices i)
    (fun j hj => congrArg Arm.size (A.setTriple_other i j state hj))
  simp only [setTriple_at] at he
  change A.centre.toNat + total (indices h) (fun j => (A.short j).size) +
       total (indices n) (fun j => ((A.setTriple i state).triple j).size) + total (indices q) (fun j => (A.quad j).size) +
       (A.triple i).size = A.rank + state.size
  unfold rank
  omega

theorem eq_of_data {A B : Config n h q} (hc : A.centre = B.centre)
    (hs : ∀ i, A.short i = B.short i) (ht : ∀ i, A.triple i = B.triple i)
    (hq : ∀ i, A.quad i = B.quad i) : A = B := by
  cases A; cases B
  cases hc; cases funext hs; cases funext ht; cases funext hq
  rfl

def listing (n h q : Nat) : Listing (Config n h q) :=
  (Listing.bool.prod ((Arm.listing.functions h).prod
    ((Arm.listing.functions n).prod (Arm.listing.functions q)))).image
    (fun p => ⟨p.1,p.2.1,p.2.2.1,p.2.2.2⟩) (fun a => (a.centre,a.short,a.triple,a.quad))
    (fun _ => rfl) (fun _ => rfl)

theorem positive_rank_has_vertex {A : Config n h q} (hi : A.Independent)
    (hr : 0 < A.rank) : ∃ v, A.Has v := by
  classical
  apply Classical.byContradiction
  intro hn
  have hc : A.centre = false := Bool.eq_false_iff.mpr (fun hh => hn ⟨.centre,hh⟩)
  have hs (i : Fin h) : A.short i = .empty := by
    have ha := fun hh : A.Has (.s1 i) => hn ⟨.s1 i, hh⟩
    have hb := fun hh : A.Has (.s2 i) => hn ⟨.s2 i, hh⟩
    have hv := hi.1 i
    cases he : A.short i <;> simp_all [Has,Arm.hasA,Arm.hasB,Arm.hasC,Arm.hasLeaf]
  have ht (i : Fin n) : A.triple i = .empty := by
    have ha := fun hh : A.Has (.t1 i) => hn ⟨.t1 i, hh⟩
    have hb := fun hh : A.Has (.t2 i) => hn ⟨.t2 i, hh⟩
    have hj := fun hh : A.Has (.t3 i) => hn ⟨.t3 i, hh⟩
    have hv := hi.2.1 i
    cases he : A.triple i <;> simp_all [Has,Arm.hasA,Arm.hasB,Arm.hasC,Arm.hasLeaf]
  have hq (i : Fin q) : A.quad i = .empty := by
    have ha := fun hh : A.Has (.q1 i) => hn ⟨.q1 i, hh⟩
    have hb := fun hh : A.Has (.q2 i) => hn ⟨.q2 i, hh⟩
    have hj := fun hh : A.Has (.q3 i) => hn ⟨.q3 i, hh⟩
    have hl := fun hh : A.Has (.q4 i) => hn ⟨.q4 i, hh⟩
    cases he : A.quad i <;> simp_all [Has,Arm.hasA,Arm.hasB,Arm.hasC,Arm.hasLeaf]
  simp [rank,hc,hs,ht,hq,Bool.toNat,Arm.size,total_const] at hr

end Config

abbrev Family (n h q : Nat) := List (Config n h q)

def Good (F : Family n h q) (r : Nat) : Prop :=
  F.Nodup ∧ (∀ A ∈ F, A.Independent ∧ A.rank = r) ∧
  (∀ A ∈ F, ∀ B ∈ F, A.Meets B)

noncomputable def rankSets (n h q r : Nat) : Family n h q :=
  select (Config.listing n h q).items (fun A => A.Independent ∧ A.rank = r)

noncomputable def star (r : Nat) (v : Vertex n h q) : Family n h q :=
  select (rankSets n h q r) (fun A => A.Has v)

theorem rankSets_mem {A : Config n h q} : A ∈ rankSets n h q r ↔ A.Independent ∧ A.rank = r := by
  rw [rankSets, mem_select]
  exact ⟨And.right, fun hh => ⟨(Config.listing n h q).full A,hh⟩⟩

theorem star_mem {A : Config n h q} {v : Vertex n h q} :
    A ∈ star r v ↔ A.Independent ∧ A.rank = r ∧ A.Has v := by
  rw [star, mem_select, rankSets_mem, and_assoc]

theorem star_nodup (r : Nat) (v : Vertex n h q) : (star r v).Nodup :=
  nodup_select (nodup_select (Config.listing n h q).nodup _) _

theorem family_good {F : Family n h q} (hr : 1 ≤ r) (hF : F.Nodup)
    (hind : ∀ A ∈ F, A.Independent ∧ A.rank = r)
    (hint : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → A.Meets B) : Good F r := by
  classical
  refine ⟨hF,hind,?_⟩
  intro A hA B hB
  by_cases he : A = B
  · subst B
    obtain ⟨v,hv⟩ := Config.positive_rank_has_vertex (hind A hA).1 (by rw [(hind A hA).2]; omega)
    exact ⟨v,hv,hv⟩
  · exact hint A hA B hB he

end Mixed
