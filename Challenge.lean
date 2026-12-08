module

public import Init

@[expose] public section

/-! # The mixed three- and four-arm spider bound

All arm lengths count edges. A length-three arm has vertices t1, t2 and t3
besides the common centre, and t3 is its leaf. The length-two arms belong
to the general graph model but the theorem sets their number to zero.
A vertex set is an unrestricted predicate. Its rank is counted on the
complete vertex enumeration. A family is a list without duplicate sets. -/

namespace PairSeat

def indices : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => ⟨0, Nat.zero_lt_succ n⟩ :: (indices n).map Fin.succ

def total (xs : List α) (weight : α → Nat) : Nat :=
  (xs.map weight).sum

noncomputable def indicator (p : Prop) : Nat := by
  classical exact if p then 1 else 0

noncomputable def count (xs : List α) (p : α → Prop) : Nat := total xs (fun x => indicator (p x))

structure Listing (α : Type) where
  items : List α
  nodup : items.Nodup
  full : ∀ a, a ∈ items

def CountingPair (xs : List α) (ys : List β) : List (α × β) :=
  xs.flatMap (fun x => ys.map (fun y => (x,y)))

end PairSeat

namespace Mixed

open PairSeat (Listing CountingPair indices count)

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

inductive Pos2 where
  | one | two
  deriving DecidableEq

def Pos2.listing : Listing Pos2 where
  items := [.one, .two]
  nodup := by decide
  full := by intro i; cases i <;> decide

def v2 (p : Fin h × Pos2) : Vertex n h q :=
  match p.2 with
  | .one => .s1 p.1
  | .two => .s2 p.1

def vs2 (n h q : Nat) : List (Vertex n h q) :=
  (CountingPair (indices h) Pos2.listing.items).map v2

inductive Pos3 where
  | one | two | three
  deriving DecidableEq

def Pos3.listing : Listing Pos3 where
  items := [.one, .two, .three]
  nodup := by decide
  full := by intro i; cases i <;> decide

def v3 (p : Fin n × Pos3) : Vertex n h q :=
  match p.2 with
  | .one => .t1 p.1
  | .two => .t2 p.1
  | .three => .t3 p.1

def vs3 (n h q : Nat) : List (Vertex n h q) :=
  (CountingPair (indices n) Pos3.listing.items).map v3

inductive Pos4 where
  | one | two | three | four
  deriving DecidableEq

def Pos4.listing : Listing Pos4 where
  items := [.one, .two, .three, .four]
  nodup := by decide
  full := by intro i; cases i <;> decide

def v4 (p : Fin q × Pos4) : Vertex n h q :=
  match p.2 with
  | .one => .q1 p.1
  | .two => .q2 p.1
  | .three => .q3 p.1
  | .four => .q4 p.1

def vs4 (n h q : Nat) : List (Vertex n h q) :=
  (CountingPair (indices q) Pos4.listing.items).map v4

def vertices (n h q : Nat) : List (Vertex n h q) :=
  .centre :: (vs2 n h q ++ (vs3 n h q ++ vs4 n h q))

abbrev VertexSet (n h q : Nat) := Vertex n h q → Prop

def IndependentSet (S : VertexSet n h q) : Prop := ∀ u v, S u → S v → ¬ Edge u v

noncomputable def vertexCard (S : VertexSet n h q) : Nat := count (vertices n h q) S

/-- For a spider with positive numbers of three- and four-edge arms, in
the entire non-strict Holroyd–Talbot rank range, the full star at the
specified three-edge-arm leaf has at least as many sets as any pairwise
intersecting family of independent sets of that rank. Its exact membership
ensures the bound is attained by this star itself. -/
theorem full_leaf_star_bound {p q r : Nat} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hb : r ≤ (p+q+1)/2) (F : List (VertexSet p 0 q)) (hF : F.Nodup)
    (hind : ∀ A ∈ F, IndependentSet A ∧ vertexCard A = r)
    (hint : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → ∃ v, A v ∧ B v) (j : Fin p) :
    ∃ S : List (VertexSet p 0 q), S.Nodup ∧
      (∀ A : VertexSet p 0 q, A ∈ S ↔ IndependentSet A ∧ vertexCard A = r ∧ A (.t3 j)) ∧
      F.length ≤ S.length := by
  sorry

end Mixed
