module

public import Mixed.Projected

@[expose] public section

namespace Mixed
open PairSeat

/-- Iterate the leaf-choice operator in the signed degree. -/
def chooseSum : Nat → (Int → Nat) → Int → Nat
  | 0, f, z => f z
  | e+1, f, z => chooseSum e f z + chooseSum e f (z-1)

def binom (e : Nat) (z : Int) : Nat :=
  chooseSum e (fun z => if z = 0 then 1 else 0) z

theorem chooseSum_add (a b : Nat) (f : Int → Nat) (z : Int) :
    chooseSum a (chooseSum b f) z = chooseSum (a+b) f z := by
  induction a generalizing z with
  | zero => simp [chooseSum]
  | succ a ih =>
    rw [show a+1+b = (a+b)+1 by omega]
    simp only [chooseSum, ih]

theorem binom_negative (e : Nat) {z : Int} (hz : z < 0) : binom e z = 0 := by
  induction e generalizing z with
  | zero => simp [binom, chooseSum, show z ≠ 0 by omega]
  | succ e ih =>
    change binom e z + binom e (z-1) = 0
    rw [ih hz, ih (by omega)]

theorem binom_zero (e : Nat) : binom e 0 = 1 := by
  induction e with
  | zero => rfl
  | succ e ih =>
    change binom e 0 + binom e (0-1) = 1
    rw [ih, binom_negative e (by omega)]

theorem binom_one (e : Nat) : binom e 1 = e := by
  induction e with
  | zero => decide
  | succ e ih =>
    change binom e 1 + binom e (1-1) = e+1
    rw [show (1:Int)-1 = 0 by decide, binom_zero, ih]

theorem binom_mono {a b : Nat} (h : a ≤ b) (z : Int) : binom a z ≤ binom b z := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le h
  subst b
  induction d with
  | zero => simp
  | succ d ih =>
    change binom a z ≤ binom (a+d) z + binom (a+d) (z-1)
    exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)

/-- Enumerate coordinatewise allowed functions. No completeness witness
or equality test on functions is required. -/
def choiceVectors (allow : α → List β) :
    (n : Nat) → (Fin n → α) → List (Fin n → β)
  | 0, _ => [fun i => Fin.elim0 i]
  | n+1, p =>
    (CountingPair (allow (p 0)) (choiceVectors allow n (fun i => p i.succ))).map
      (fun af => Fin.cases af.1 af.2)

theorem choiceVectors_mem (allow : α → List β) (p : Fin n → α) (f : Fin n → β) :
    f ∈ choiceVectors allow n p ↔ ∀ i, f i ∈ allow (p i) := by
  induction n with
  | zero =>
    constructor
    · intro _ i; exact Fin.elim0 i
    · intro _
      have hf : (fun i : Fin 0 => Fin.elim0 i) = f := funext (fun i => Fin.elim0 i)
      rw [← hf]
      exact .head _
  | succ n ih =>
    rw [choiceVectors]
    constructor
    · intro h
      obtain ⟨⟨u,g⟩, hmem, rfl⟩ := List.mem_map.mp h
      obtain ⟨ha,hg⟩ := mem_countingPair.mp hmem
      refine Fin.cases ?_ (fun i => ?_)
      · simpa using ha
      · simpa using (ih _ _).mp hg i
    · intro h
      refine List.mem_map.mpr ⟨(f 0, fun i => f i.succ), ?_, ?_⟩
      · exact mem_countingPair.mpr ⟨h 0, (ih _ _).mpr (fun i => h i.succ)⟩
      · exact funext (Fin.cases (by simp) (fun _ => by simp))

theorem choiceVectors_nodup (allow : α → List β) (hn : ∀ a, (allow a).Nodup)
    (p : Fin n → α) : (choiceVectors allow n p).Nodup := by
  induction n with
  | zero => simp [choiceVectors]
  | succ n ih =>
    rw [choiceVectors]
    apply nodup_map_on _ (nodup_countingPair (hn _) (ih _))
    intro ⟨u,f⟩ _ ⟨v,g⟩ _ h
    apply Prod.ext
    · simpa using congrArg (fun (u : Fin (n+1) → β) => u 0) h
    · funext i
      simpa using congrArg (fun (u : Fin (n+1) → β) => u i.succ) h

def vectorSize (size : β → Nat) (f : Fin n → β) : Nat :=
  total (indices n) (fun i => size (f i))

theorem vectorSize_cons (size : β → Nat) (u : β) (f : Fin n → β) :
    vectorSize size (Fin.cases u f) = size u + vectorSize size f := by
  simp [vectorSize, indices, total_map]

/-- Count lifted coordinates with an arbitrary continuation. Each available
coordinate has one base option and possibly one additional rank-one choice. -/
theorem choiceVectors_count (allow : α → List β) (sz : β → Nat)
    (base free : α → Nat) (valid : α → Prop)
    (hb : ∀ x, free x ≤ 1)
    (hl : ∀ x, valid x → ∀ (f : Int → Nat) (z : Int),
        total (allow x) (fun y => f (z - (sz y : Int))) =
        f (z - (base x : Int)) + free x * f (z - (base x : Int) - 1))
    (p : Fin n → α) (hp : ∀ i, valid (p i)) (f : Int → Nat) (z : Int) :
    total (choiceVectors allow n p) (fun a => f (z - (vectorSize sz a : Int))) =
      chooseSum (vectorSize free p) f (z - (vectorSize base p : Int)) := by
  induction n generalizing z with
  | zero =>
    simp [choiceVectors, vectorSize, indices, chooseSum]
  | succ n ih =>
    let q : Fin n → α := fun i => p i.succ
    have hsplit :
        total (choiceVectors allow (n+1) p) (fun a => f (z - (vectorSize sz a : Int))) =
        total (allow (p 0)) (fun u =>
          total (choiceVectors allow n q) (fun a => f ((z - (sz u : Int)) - (vectorSize sz a : Int)))) := by
      rw [choiceVectors, total_map, total_countingPair]
      apply total_congr_on
      intro u _
      apply total_congr_on
      intro a _
      rw [vectorSize_cons]
      dsimp only
      congr 1
      omega
    rw [hsplit]
    have he :
        total (allow (p 0)) (fun u =>
          total (choiceVectors allow n q) (fun a => f ((z - (sz u : Int)) - (vectorSize sz a : Int)))) =
        total (allow (p 0)) (fun u =>
          chooseSum (vectorSize free q) f ((z - (vectorSize base q : Int)) - (sz u : Int))) := by
      apply total_congr_on
      intro u _
      rw [ih q (fun i => hp i.succ)]
      congr 1
      omega
    rw [he, hl _ (hp 0)]
    have hb' : vectorSize base p = base (p 0) + vectorSize base q := by
      simp only [vectorSize, indices, total_cons, total_map, q] <;> rfl
    have hf' : vectorSize free p = free (p 0) + vectorSize free q := by
      simp only [vectorSize, indices, total_cons, total_map, q] <;> rfl
    rw [hb', hf']
    simp only [Int.natCast_add]
    have hz : z - (vectorSize base q : Int) - (base (p 0) : Int) =
        z - ((base (p 0) : Int) + (vectorSize base q : Int)) := by omega
    rw [hz]
    have hp01 : free (p 0) = 0 ∨ free (p 0) = 1 := by have := hb (p 0); omega
    rcases hp01 with hh | hh
    · simp [hh]
    · rw [hh, Nat.add_comm 1]
      simp [chooseSum]

def shortChoices : Bool → Bool → List Arm
  | false, false => [.empty,.a]
  | false, true => [.b]
  | true, false => [.empty]
  | true, true => [.b]

def tripleChoices : Bool → PairSeat.Arm → List Arm
  | false, .empty => [.empty,.b]
  | false, .a => [.a]
  | false, .leaf => [.c]
  | false, .ends => [.ac]
  | true, .empty => [.empty]
  | true, .a => [.b]
  | true, .leaf => [.c]
  | _, _ => []

theorem shortChoices_mem (root b : Bool) (x : Arm) :
    x ∈ shortChoices root b ↔ (¬ x.hasC ∧ ¬ x.hasLeaf) ∧
       (root = true → ¬ x.hasA) ∧ decide x.hasB = b := by
  cases root <;> cases b <;> cases x <;>
    decide

set_option linter.constructorNameAsVariable false in
theorem tripleChoices_mem (root : Bool) (a : PairSeat.Arm) (x : Arm) :
    x ∈ tripleChoices root a ↔ ¬ x.hasLeaf ∧
      (root = true → ¬ x.hasA) ∧ projectArm root x = a := by
  cases root <;> cases a <;> cases x <;>
    decide

theorem shortChoices_nodup (root b : Bool) : (shortChoices root b).Nodup := by
  cases root <;> cases b <;> decide

set_option linter.constructorNameAsVariable false in
theorem tripleChoices_nodup (root : Bool) (a : PairSeat.Arm) :
    (tripleChoices root a).Nodup := by
  cases root <;> cases a <;> decide

def lifts (root : Bool) (P : Projected n h) : List (Config n h 0) :=
  (CountingPair (choiceVectors (shortChoices root) h P.single)
    (choiceVectors (tripleChoices root) n P.paired.arm)).map
    (fun p => ⟨root,p.1,p.2,fun i => Fin.elim0 i⟩)

theorem lifts_nodup (root : Bool) (P : Projected n h) : (lifts root P).Nodup := by
  apply nodup_map_on _ (nodup_countingPair
    (choiceVectors_nodup _ (shortChoices_nodup root) _)
    (choiceVectors_nodup _ (tripleChoices_nodup root) _))
  intro a _ b _ he
  exact Prod.ext (congrArg Config.short he) (congrArg Config.triple he)

theorem lifts_mem {root : Bool} {P : Projected n h} (hc : P.paired.centre = false)
    {A : Config n h 0} :
    A ∈ lifts root P ↔ A.centre = root ∧ A.Independent ∧ project A = P := by
  constructor
  · intro hm
    obtain ⟨⟨s,t⟩,hs,rfl⟩ := List.mem_map.mp hm
    have hS (i : Fin h) := (shortChoices_mem root (P.single i) (s i)).mp
      ((choiceVectors_mem _ _ _).mp (mem_countingPair.mp hs).1 i)
    have hT (i : Fin n) := (tripleChoices_mem root (P.paired.arm i) (t i)).mp
      ((choiceVectors_mem _ _ _).mp (mem_countingPair.mp hs).2 i)
    refine ⟨rfl,⟨fun i => (hS i).1,fun i => (hT i).1,fun hr =>
      ⟨fun i => (hS i).2.1 hr,fun i => (hT i).2.1 hr,fun i => Fin.elim0 i⟩⟩, ?_⟩
    have h1 : (project (⟨root,s,t,fun i => Fin.elim0 i⟩ : Config n h 0)).paired =
        P.paired := PairSeat.Config.eq_of_centre_arm hc.symm (fun i => (hT i).2.2)
    have h2 : (project (⟨root,s,t,fun i => Fin.elim0 i⟩ : Config n h 0)).single =
        P.single := funext (fun i => (hS i).2.2)
    cases e : project (⟨root,s,t,fun i => Fin.elim0 i⟩ : Config n h 0)
    cases P
    rw [e] at h1 h2
    cases h1; cases h2
    rfl
  · rintro ⟨e,hi,hp⟩
    refine List.mem_map.mpr ⟨(A.short,A.triple),mem_countingPair.mpr ⟨?_,?_⟩,?_⟩
    · apply (choiceVectors_mem _ _ _).mpr
      intro i
      apply (shortChoices_mem _ _ _).mpr
      refine ⟨hi.1 i, fun hh => (hi.2.2 (e.trans hh)).1 i, ?_⟩
      exact congrArg (fun P : Projected n h => P.single i) hp
    · apply (choiceVectors_mem _ _ _).mpr
      intro i
      apply (tripleChoices_mem _ _ _).mpr
      refine ⟨hi.2.1 i, fun hh => (hi.2.2 (e.trans hh)).2.1 i, ?_⟩
      rw [← e]
      exact congrArg (fun P : Projected n h => P.paired.arm i) hp
    · cases A with
      | mk c s t q =>
        change c = root at e
        subst c
        have hq : (fun i => Fin.elim0 i : Fin 0 → Arm) = q := funext (fun i => Fin.elim0 i)
        simp only [hq]

noncomputable def complete (r : Nat) (P : Projected n h) : List (Config n h 0) :=
  if P.paired.centre = false then
    select (lifts false P ++ lifts true P) (fun A => A.rank = r)
  else []

theorem complete_mem {r : Nat} {P : Projected n h} {A : Config n h 0} :
    A ∈ complete r P ↔ A.Independent ∧ A.rank = r ∧ project A = P := by
  by_cases hc : P.paired.centre = false
  · rw [complete, if_pos hc, mem_select, List.mem_append, lifts_mem hc, lifts_mem hc]
    constructor
    · rintro ⟨hl,hr⟩
      rcases hl with ⟨_,hi,hp⟩ | ⟨_,hi,hp⟩ <;> exact ⟨hi,hr,hp⟩
    · rintro ⟨hi,hr,hp⟩
      cases ha : A.centre
      · exact ⟨.inl ⟨rfl,hi,hp⟩,hr⟩
      · exact ⟨.inr ⟨rfl,hi,hp⟩,hr⟩
  · rw [complete, if_neg hc]
    constructor
    · intro hm; cases hm
    · rintro ⟨_,_,hp⟩
      exact False.elim (hc (congrArg (fun P : Projected n h => P.paired.centre) hp).symm)

theorem complete_nodup (r : Nat) (P : Projected n h) : (complete r P).Nodup := by
  unfold complete
  split
  · rename_i hc
    apply nodup_select
    apply List.pairwise_append.mpr
    refine ⟨lifts_nodup false P,lifts_nodup true P,?_⟩
    intro A ha B hb he
    have ha' := (lifts_mem hc).mp ha
    have hb' := (lifts_mem hc).mp hb
    have e : false = true := ha'.1.symm.trans ((congrArg Config.centre he).trans hb'.1)
    cases e
  · exact List.nodup_nil

noncomputable def weight (r : Nat) (P : Projected n h) : Nat := (complete r P).length

theorem complete_leaf_iff {r : Nat} {P : Projected n h} {A : Config n h 0}
    (hA : A ∈ complete r P) (j : Fin n) : A.Has (.t3 j) ↔ P.paired.Has (.leaf j) := by
  rw [← (complete_mem.mp hA).2.2]
  change (A.triple j).hasC ↔ (projectArm A.centre (A.triple j)).hasLeaf
  cases hc : A.centre <;> cases hx : A.triple j <;>
    simp [projectArm, Arm.hasC, PairSeat.Arm.hasLeaf]

end Mixed


namespace Mixed
open PairSeat

def shortFreedom (root b : Bool) : Nat := if root || b then 0 else 1

def tripleFreedom (root : Bool) (x : PairSeat.Arm) : Nat :=
  if root = false ∧ x = .empty then 1 else 0

set_option linter.constructorNameAsVariable false in
def tripleAllowed (root : Bool) (a : PairSeat.Arm) : Prop :=
  a ≠ .b ∧ (root = true → a ≠ .ends)

theorem shortFreedom_le (root b : Bool) : shortFreedom root b ≤ 1 := by
  cases root <;> cases b <;> decide

theorem tripleFreedom_le (root : Bool) (x : PairSeat.Arm) : tripleFreedom root x ≤ 1 := by
  cases root <;> cases x <;> decide

private theorem shortChoice_mass (root b : Bool) (f : Int → Nat) (z : Int) :
    total (shortChoices root b) (fun u => f (z - (u.size : Int))) =
       f (z - (b.toNat : Int)) + shortFreedom root b * f (z - (b.toNat : Int) - 1) := by
  cases root <;> cases b <;>
    simp [shortChoices, shortFreedom, Arm.size, Bool.toNat]

set_option linter.constructorNameAsVariable false in
private theorem tripleChoice_mass (root : Bool) (a : PairSeat.Arm)
    (ha : tripleAllowed root a) (f : Int → Nat) (z : Int) :
    total (tripleChoices root a) (fun u => f (z - (u.size : Int))) =
       f (z - (a.endSize : Int)) + tripleFreedom root a * f (z - (a.endSize : Int) - 1) := by
  cases root <;> cases a <;>
    simp [shortChoices, tripleChoices, tripleFreedom, tripleAllowed, Arm.size,
      PairSeat.Arm.endSize] at ha ⊢

theorem lifts_count_rank (r : Nat) (root : Bool) (P : Projected n h)
    (hp : ∀ i, tripleAllowed root (P.paired.arm i)) :
    count (lifts root P) (fun A => A.rank = r) =
      binom (vectorSize (shortFreedom root) P.single +
          vectorSize (tripleFreedom root) P.paired.arm)
        ((r : Int) - (root.toNat : Int) -
          (vectorSize Bool.toNat P.single : Int) -
          (vectorSize PairSeat.Arm.endSize P.paired.arm : Int)) := by
  classical
  let z : Int := (r : Int) - (root.toNat : Int)
  let f : Int → Nat := fun t => if t = 0 then 1 else 0
  let SS := choiceVectors (shortChoices root) h P.single
  let TS := choiceVectors (tripleChoices root) n P.paired.arm
  let bT := vectorSize PairSeat.Arm.endSize P.paired.arm
  let fT := vectorSize (tripleFreedom root) P.paired.arm
  let bS := vectorSize Bool.toNat P.single
  let fS := vectorSize (shortFreedom root) P.single
  have he :
      count (lifts root P) (fun A => A.rank = r) =
      total SS (fun s => total TS (fun t =>
        f ((z - (vectorSize Arm.size s : Int)) - (vectorSize Arm.size t : Int)))) := by
    unfold count lifts
    rw [total_map, total_countingPair]
    apply total_congr_on
    intro s _
    apply total_congr_on
    intro t _
    have hr : (⟨root,s,t,fun i => Fin.elim0 i⟩ : Config n h 0).rank = root.toNat +
        vectorSize Arm.size s + vectorSize Arm.size t := by simp [Config.rank, vectorSize, indices]
    dsimp only
    rw [hr]
    have eq : root.toNat + vectorSize Arm.size s + vectorSize Arm.size t = r ↔
        (z - (vectorSize Arm.size s : Int)) - (vectorSize Arm.size t : Int) = 0 := by
      dsimp [z]
      omega
    rw [indicator_congr eq]
    simp [indicator, f]
  rw [he]
  have ht :
      total SS (fun s => total TS (fun t =>
        f ((z - (vectorSize Arm.size s : Int)) - (vectorSize Arm.size t : Int)))) =
      total SS (fun s => chooseSum fT f ((z - (bT : Int)) - (vectorSize Arm.size s : Int))) := by
    apply total_congr_on
    intro s _
    have hbase := choiceVectors_count (tripleChoices root) Arm.size PairSeat.Arm.endSize
      (tripleFreedom root) (tripleAllowed root) (tripleFreedom_le root)
      (tripleChoice_mass root) P.paired.arm hp f (z - (vectorSize Arm.size s : Int))
    rw [hbase]
    congr 1
    omega
  rw [ht]
  have hs := choiceVectors_count (shortChoices root) Arm.size Bool.toNat
    (shortFreedom root) (fun _ => True) (shortFreedom_le root)
    (fun b _ => shortChoice_mass root b) P.single (fun _ => trivial)
    (chooseSum fT f) (z - (bT : Int))
  rw [hs, chooseSum_add]
  change chooseSum (fS+fT) f ((z - (bT : Int)) - (bS : Int)) =
    chooseSum (fS+fT) f ((z - (bS : Int)) - (bT : Int))
  congr 1
  omega

theorem paired_not_middle (P : PairSeat.Config m) (hb : PairSeat.Profile P .middle = 0)
    (i : Fin m) : P.arm i ≠ .b := by
  intro hi
  have hv : count (indices m) (fun j => j = i) ≤ PairSeat.Profile P .middle := by
    unfold PairSeat.Profile count
    apply total_mono
    intro j _
    classical
    by_cases h : j = i
    · subst j; simp [hi, PairSeat.Arm.shape, indicator]
    · simp [h, indicator]
  rw [count_once (nodup_indices m) (mem_indices i), hb] at hv
  omega

theorem paired_not_double (P : PairSeat.Config m) (hb : PairSeat.Profile P .double = 0)
    (i : Fin m) : P.arm i ≠ .ends := by
  intro hi
  have hv : count (indices m) (fun j => j = i) ≤ PairSeat.Profile P .double := by
    unfold PairSeat.Profile count
    apply total_mono
    intro j _
    classical
    by_cases h : j = i
    · subst j; simp [hi, PairSeat.Arm.shape, indicator]
    · simp [h, indicator]
  rw [count_once (nodup_indices m) (mem_indices i), hb] at hv
  omega

private theorem bool_mass_eq_count (xs : List α) (f : α → Bool) :
    total xs (fun x => (f x).toNat) = count xs (fun x => f x = true) := by
  apply total_congr_on
  intro x _
  classical
  cases h : f x <;> simp [h, Bool.toNat, indicator]

private theorem short_unrooted_free (f : Fin h → Bool) :
    vectorSize (shortFreedom false) f + vectorSize Bool.toNat f = h := by
  unfold vectorSize
  rw [← total_add]
  calc
    _ = total (indices h) (fun _ => 1) := by
      apply total_congr_on
      intro i _
      cases hi : f i <;> decide
    _ = h := (total_one _).trans (length_indices h)

private theorem triple_unrooted_free (f : Fin n → PairSeat.Arm) :
    vectorSize (tripleFreedom false) f = count (indices n) (fun i => (f i).shape = .empty) := by
  apply total_congr_on
  intro i _
  classical
  cases hi : f i <;> simp [hi, tripleFreedom, PairSeat.Arm.shape, indicator]

private theorem short_rooted_free (f : Fin h → Bool) :
    vectorSize (shortFreedom true) f = 0 := by
  unfold vectorSize
  simp [shortFreedom, total_const]

private theorem triple_rooted_free (f : Fin n → PairSeat.Arm) :
    vectorSize (tripleFreedom true) f = 0 := by
  unfold vectorSize
  simp [tripleFreedom, total_const]

/-- The selected endpoints use at most one occupied-arm position per singleton
and two per double. Equivalently, k-d is at most the total number of arms. -/
theorem card_le_arms_add_doubles (P : Projected n h) (hP : P.Valid) :
    P.card ≤ n+h+P.doubles := by
  have ha := short_unrooted_free P.single
  have hb := PairSeat.profile_sum P.paired
  have hc : vectorSize Bool.toNat P.single = count (indices h) (fun i => P.single i = true) :=
    bool_mass_eq_count _ _
  rw [hc] at ha
  have hd : PairSeat.Profile P.paired .middle = 0 := hP.2
  rw [hd] at hb
  unfold Projected.card Projected.doubles PairSeat.seats
  omega

private theorem base_degree (P : Projected n h) :
    vectorSize Bool.toNat P.single + vectorSize PairSeat.Arm.endSize P.paired.arm = P.card := by
  have hv : vectorSize Bool.toNat P.single = count (indices h) (fun i => P.single i = true) :=
    bool_mass_eq_count _ _
  rw [hv]
  have hd : vectorSize PairSeat.Arm.endSize P.paired.arm =
      PairSeat.Profile P.paired .single + PairSeat.Profile P.paired .double * 2 :=
    PairSeat.endsize_profile P.paired
  rw [hd]
  unfold Projected.card PairSeat.seats
  omega

private theorem lift_free_degree (P : Projected n h) (hP : P.Valid) :
    vectorSize (shortFreedom false) P.single + vectorSize (tripleFreedom false) P.paired.arm =
      n+h+P.doubles-P.card := by
  have ha := short_unrooted_free P.single
  have he := triple_unrooted_free P.paired.arm
  change _ = PairSeat.Profile P.paired .empty at he
  rw [he]
  have hb := PairSeat.profile_sum P.paired
  have hz : PairSeat.Profile P.paired .middle = 0 := hP.2
  rw [hz] at hb
  have hc : vectorSize Bool.toNat P.single = count (indices h) (fun i => P.single i = true) :=
    bool_mass_eq_count _ _
  rw [hc] at ha
  unfold Projected.card Projected.doubles PairSeat.seats
  omega

theorem completion_unrooted_exact (r : Nat) (P : Projected n h) (hP : P.Valid) :
    count (lifts false P) (fun A => A.rank = r) =
      binom (n+h+P.doubles-P.card) ((r : Int)-(P.card : Int)) := by
  rw [lifts_count_rank r false P (fun i => ⟨paired_not_middle P.paired hP.2 i, by simp⟩),
    lift_free_degree P hP]
  have he := base_degree P
  change chooseSum (n+h+P.doubles-P.card) _ ((r : Int)-0 -
    (vectorSize Bool.toNat P.single : Int) - (vectorSize PairSeat.Arm.endSize P.paired.arm : Int)) = _
  congr 1
  omega

theorem completion_rooted_exact (r : Nat) (P : Projected n h) (hP : P.Valid) :
    count (lifts true P) (fun A => A.rank = r) =
      indicator (P.card+1=r ∧ P.doubles=0) := by
  classical
  by_cases hd : P.doubles = 0
  · rw [lifts_count_rank r true P (fun i =>
      ⟨paired_not_middle P.paired hP.2 i, fun _ => paired_not_double P.paired hd i⟩),
      short_rooted_free, triple_rooted_free]
    have he := base_degree P
    change (if (r : Int) - 1 - (vectorSize Bool.toNat P.single : Int) -
      (vectorSize PairSeat.Arm.endSize P.paired.arm : Int) = 0 then 1 else 0) = _
    have hiff : (r : Int)-1-(vectorSize Bool.toNat P.single : Int)-
        (vectorSize PairSeat.Arm.endSize P.paired.arm : Int)=0 ↔
        P.card+1=r ∧ P.doubles=0 := by omega
    by_cases hz : P.card + 1 = r ∧ P.doubles = 0
    · simp [indicator,hz,hiff.mpr hz]
    · have hne : ¬ ((r : Int)-1-(vectorSize Bool.toNat P.single : Int)-
        (vectorSize PairSeat.Arm.endSize P.paired.arm : Int)=0) := fun h => hz (hiff.mp h)
      rw [if_neg hne]
      simp [indicator,hz]
  · have hz : lifts true P = [] := by
      apply Classical.byContradiction
      intro hn
      obtain ⟨A,hA⟩ : ∃ A, A ∈ lifts true P := by
        cases hh : lifts true P with
        | nil => exact False.elim (hn hh)
        | cons a xs => exact ⟨a,.head xs⟩
      have hh := (lifts_mem hP.1).mp hA
      have hf : PairSeat.Profile P.paired .double = 0 := by
        apply count_zero
        intro i _ hi
        have hm := hh.2.1.2.1 i
        have hn := (hh.2.1.2.2 hh.1).2.1 i
        have hp := congrArg (fun Q : Projected n h => Q.paired.arm i) hh.2.2
        change projectArm A.centre (A.triple i) = P.paired.arm i at hp
        rw [← hp, hh.1] at hi
        cases he : A.triple i <;>
          simp [he, Arm.hasLeaf, Arm.hasA, projectArm, PairSeat.Arm.shape] at hi hn hm
      exact hd hf
    rw [hz]
    simp [count, indicator, hd]

/-- Formula (3), in signed degree. The upper argument is the number of empty
arms; the second summand is the unique lift containing the centre, if legal. -/
theorem weight_exact (r : Nat) (P : Projected n h) (hP : P.Valid) :
    weight r P = binom (n+h+P.doubles-P.card) ((r : Int)-(P.card : Int)) +
      indicator (P.card+1=r ∧ P.doubles=0) := by
  unfold weight complete
  rw [if_pos hP.1, ← count_length]
  have hsplit : count (lifts false P ++ lifts true P) (fun A => A.rank = r) =
      count (lifts false P) (fun A => A.rank = r) +
      count (lifts true P) (fun A => A.rank = r) := total_append _ _ _
  rw [hsplit, completion_unrooted_exact r P hP, completion_rooted_exact r P hP]

theorem weight_congr {r : Nat} {P Q : Projected n h}
    (hP : P.Valid) (hQ : Q.Valid) (hk : P.card = Q.card) (hd : P.doubles = Q.doubles) :
    weight r P = weight r Q := by
  rw [weight_exact r P hP, weight_exact r Q hQ, hk, hd]

/-- Moving a singleton to the paired part does not reduce mass at fixed k.
When a new double eliminates the centre lift, at least one new one-step
completion appears in the centre-free part. -/
theorem weight_mono {r : Nat} {P Q : Projected n h}
    (hP : P.Valid) (hQ : Q.Valid) (hk : P.card = Q.card) (hd : P.doubles ≤ Q.doubles) :
    weight r P ≤ weight r Q := by
  classical
  have he : n+h+P.doubles-P.card ≤ n+h+Q.doubles-Q.card := by omega
  rw [weight_exact r P hP, weight_exact r Q hQ, hk]
  by_cases hp : Q.card+1=r ∧ P.doubles=0
  · by_cases hq : Q.doubles = 0
    · simp [indicator, hp, hp.1, hq]
    · have h1 : (r : Int)-(Q.card : Int)=1 := by omega
      rw [h1, binom_one, binom_one]
      simp [indicator, hp, hq]
      have hcap := card_le_arms_add_doubles P hP
      omega
  · rw [show indicator (Q.card+1=r ∧ P.doubles=0) = 0 by simp [indicator,hp], Nat.add_zero]
    have hh := binom_mono he ((r : Int)-(Q.card : Int))
    rw [hk] at hh
    exact Nat.le_trans hh (Nat.le_add_right _ _)

/-- Fixed cardinality among freely selected, labelled single positions. -/
theorem single_layer_count (h b : Nat) :
    count ((Listing.bool.functions h).items)
        (fun f => count (indices h) (fun i => f i = true) = b) =
      binom h (b : Int) := by
  classical
  let option : Unit → List Bool := fun _ => [false,true]
  let vectors := choiceVectors option h (fun _ => ())
  have hp : vectors.Perm (Listing.bool.functions h).items := by
    apply perm_of_mem_iff (choiceVectors_nodup _ (by intro u; cases u; decide) _)
      (Listing.bool.functions h).nodup
    intro f
    refine ⟨fun _ => (Listing.bool.functions h).full _,fun _ => ?_⟩
    exact (choiceVectors_mem _ _ _).mpr (fun i => by cases hi : f i <;> simp [option,hi])
  have hchange :
      count ((Listing.bool.functions h).items)
        (fun f => count (indices h) (fun i => f i = true) = b) =
      total vectors (fun f => if (b : Int) - (vectorSize Bool.toNat f : Int) = 0 then 1 else 0) := by
    unfold count
    rw [← total_perm hp]
    apply total_congr_on
    intro f _
    have he : vectorSize Bool.toNat f = total (indices h) (fun i => indicator (f i = true)) :=
      bool_mass_eq_count _ _
    have hiff : total (indices h) (fun i => indicator (f i = true)) = b ↔
        (b : Int) - (vectorSize Bool.toNat f : Int) = 0 := by omega
    rw [indicator_congr hiff]
    by_cases hh : (b : Int) - (vectorSize Bool.toNat f : Int) = 0 <;> simp [indicator, hh]
  rw [hchange]
  have hv := choiceVectors_count option Bool.toNat (fun _ => 0) (fun _ => 1)
    (fun _ => True) (fun _ => by simp)
    (fun _ _ f z => by simp [option, Bool.toNat])
    (fun _ : Fin h => ()) (fun _ => trivial) (fun z => if z=0 then 1 else 0) (b : Int)
  simpa [binom, vectorSize, total_const] using hv

end Mixed
