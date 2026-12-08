module

public import Mixed.Model

@[expose] public section

namespace Mixed
open PairSeat Config

namespace Shortening

private theorem config_ext {A B : Config n h q}
    (hc : A.centre = B.centre) (hs : ∀ i, A.short i = B.short i)
    (ht : ∀ i, A.triple i = B.triple i) (hq : ∀ i, A.quad i = B.quad i) : A = B := by
  cases A
  cases B
  cases hc
  cases funext hs
  cases funext ht
  cases funext hq
  rfl

private def down3 : Arm → Arm
  | .leaf => .c
  | .al => .ac
  | x => x

private def down2 : Arm → Arm
  | .al => .a
  | .bl => .b
  | _ => .empty

private def up2 : Arm → Arm
  | .a => .al
  | .b => .bl
  | _ => .leaf

private def first (A : Config n h (q+1)) : Arm := A.quad 0

def long (A : Config n h (q+1)) : Config (n+1) h q :=
  ⟨A.centre, A.short, Fin.cases (down3 (first A)) A.triple, fun i => A.quad i.succ⟩

def short (A : Config n h (q+1)) : Config n (h+1) q :=
  ⟨A.centre, Fin.cases (down2 (first A)) A.short, A.triple, fun i => A.quad i.succ⟩

def liftLong (B : Config (n+1) h q) : Config n h (q+1) :=
  ⟨B.centre, B.short, (fun i => B.triple i.succ), Fin.cases (B.triple 0) B.quad⟩

def liftShort (B : Config n (h+1) q) : Config n h (q+1) :=
  ⟨B.centre, (fun i => B.short i.succ), B.triple, Fin.cases (up2 (B.short 0)) B.quad⟩

def alt (A : Config n h (q+1)) : Config n h (q+1) := liftLong (long A)

@[simp] private theorem long_triple0 (A : Config n h (q+1)) :
    (long A).triple 0 = down3 (first A) := by simp [long]
@[simp] private theorem long_triple_succ (A : Config n h (q+1)) (i : Fin n) :
    (long A).triple i.succ = A.triple i := by simp [long]
@[simp] private theorem short_short0 (A : Config n h (q+1)) :
    (short A).short 0 = down2 (first A) := by simp [short]
@[simp] private theorem short_short_succ (A : Config n h (q+1)) (i : Fin h) :
    (short A).short i.succ = A.short i := by simp [short]
@[simp] private theorem alt_quad0 (A : Config n h (q+1)) :
    (alt A).quad 0 = down3 (first A) := by simp [alt, liftLong]
@[simp] private theorem alt_quad_succ (A : Config n h (q+1)) (i : Fin q) :
    (alt A).quad i.succ = A.quad i.succ := by simp [alt, liftLong, long]

private theorem long_valid {A : Config n h (q+1)} (ha : A.Independent)
    (hn : first A ≠ .bl) : (long A).Independent := by
  refine ⟨ha.1, ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [long_triple0]; cases h : first A <;>
        simp_all [down3, Arm.hasLeaf]
    · simpa only [long_triple_succ] using ha.2.1 j
  · intro hr
    have hc := ha.2.2 hr
    refine ⟨hc.1, ?_, fun _ => hc.2.2 _⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · have h0 := hc.2.2 0
      change ¬ (first A).hasA at h0
      simp only [long_triple0]
      cases h : first A <;> simp_all [down3, Arm.hasA]
    · simpa only [long_triple_succ] using hc.2.1 j

private theorem short_valid {A : Config n h (q+1)} (ha : A.Independent) :
    (short A).Independent := by
  refine ⟨?_, ha.2.1, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [short_short0]
      cases h : first A <;> simp [h, down2, Arm.hasC, Arm.hasLeaf]
    · simpa only [short_short_succ] using ha.1 j
  · intro hr
    have hc := ha.2.2 hr
    refine ⟨?_, hc.2.1, fun _ => hc.2.2 _⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · have h0 := hc.2.2 0
      change ¬ (first A).hasA at h0
      simp only [short_short0]
      cases h : first A <;> simp_all [down2, Arm.hasA]
    · simpa only [short_short_succ] using hc.1 j

private theorem liftLong_valid {B : Config (n+1) h q} (hb : B.Independent) :
    (liftLong B).Independent := by
  refine ⟨hb.1, fun i => hb.2.1 i.succ, ?_⟩
  intro hc
  have hh := hb.2.2 hc
  refine ⟨hh.1, fun i => hh.2.1 i.succ, ?_⟩
  intro i
  exact Fin.cases (hh.2.1 0) (fun j => hh.2.2 j) i

private theorem liftShort_valid {B : Config n (h+1) q} (hb : B.Independent) :
    (liftShort B).Independent := by
  refine ⟨fun i => hb.1 i.succ, hb.2.1, ?_⟩
  intro hc
  have hh := hb.2.2 hc
  refine ⟨fun i => hh.1 i.succ, hh.2.1, ?_⟩
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · have h0 := hh.1 0
    change ¬ (up2 (B.short 0)).hasA
    cases hs : B.short 0 <;> simp_all [up2, Arm.hasA]
  · change ¬ (B.quad j).hasA
    exact hh.2.2 j

private theorem long_rank (A : Config n h (q+1)) : (long A).rank = A.rank := by
  have hz : (down3 (first A)).size = (first A).size := by
    cases hh : first A <;> rfl
  change _ + total (indices (n+1)) _ + _ = _ + total (indices (q+1)) _
  simp only [rank, long, indices, total_cons, total_map, Fin.cases_zero, Fin.cases_succ]
  change A.centre.toNat + total (indices h) (fun i => (A.short i).size) +
    ((down3 (first A)).size + total (indices n) (fun i => (A.triple i).size)) +
    total (indices q) (fun i => (A.quad i.succ).size) =
    A.centre.toNat + total (indices h) (fun i => (A.short i).size) +
    total (indices n) (fun i => (A.triple i).size) +
    ((first A).size + total (indices q) (fun i => (A.quad i.succ).size))
  omega

private theorem short_rank {A : Config n h (q+1)} (hl : (first A).hasLeaf) :
    (short A).rank + 1 = A.rank := by
  have hz : (down2 (first A)).size + 1 = (first A).size := by
    cases hh : first A <;> simp_all [down2, Arm.size, Arm.hasLeaf]
  simp only [rank, short, indices, total_cons, total_map, Fin.cases_zero, Fin.cases_succ]
  change A.centre.toNat + ((down2 (first A)).size + total (indices h) (fun i => (A.short i).size)) +
    total (indices n) (fun i => (A.triple i).size) + total (indices q) (fun i => (A.quad i.succ).size) + 1 =
    A.centre.toNat + total (indices h) (fun i => (A.short i).size) +
    total (indices n) (fun i => (A.triple i).size) +
    ((first A).size + total (indices q) (fun i => (A.quad i.succ).size))
  omega

private theorem liftLong_tail (A : Config n h (q+1)) (i : Fin q) :
    (liftLong (long A)).quad i.succ = A.quad i.succ := by simp [liftLong, long]

private theorem liftShort_short {A : Config n h (q+1)} (hl : (first A).hasLeaf) :
    liftShort (short A) = A := by
  refine config_ext (A := liftShort (short A)) (B := A) rfl (fun i => short_short_succ A i) (fun _ => rfl) ?_
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · change up2 ((short A).short 0) = first A
    rw [short_short0]
    cases hh : first A <;> simp_all [down2, up2, Arm.hasLeaf]
  · simp [liftShort, short]

private theorem liftLong_long {A : Config n h (q+1)} (hl : ¬ (first A).hasLeaf) :
    liftLong (long A) = A := by
  refine config_ext (A := liftLong (long A)) (B := A) rfl (fun _ => rfl) (fun i => long_triple_succ A i) ?_
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · change (alt A).quad 0 = _
    rw [alt_quad0]
    change down3 (first A) = first A
    cases hh : first A <;> simp_all [down3, Arm.hasLeaf]
  · exact liftLong_tail A j

private theorem long_liftLong {B : Config (n+1) h q} (hb : B.Independent) :
    long (liftLong B) = B := by
  refine config_ext (A := long (liftLong B)) (B := B) rfl (fun _ => rfl) ?_ (fun i => by simp [long,liftLong])
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · have h0 := hb.2.1 0
    rw [long_triple0]
    have hfirst : first (liftLong B) = B.triple 0 := by simp [first,liftLong]
    rw [hfirst]
    cases h : B.triple 0 <;> simp_all [down3, Arm.hasLeaf]
  · simp [liftLong]

private theorem short_liftShort {B : Config n (h+1) q} (hb : B.Independent) :
    short (liftShort B) = B := by
  refine config_ext (A := short (liftShort B)) (B := B) rfl ?_ (fun _ => rfl) (fun i => by simp [short,liftShort])
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · obtain ⟨hc, hl⟩ := hb.1 0
    rw [short_short0]
    have hfirst : first (liftShort B) = up2 (B.short 0) := by simp [first,liftShort]
    rw [hfirst]
    cases h : B.short 0 <;> simp_all [down2, up2, Arm.hasC, Arm.hasLeaf]
  · simp [liftShort]

private theorem liftLong_has_no_leaf {B : Config (n+1) h q} (hb : B.Independent) :
    ¬ (first (liftLong B)).hasLeaf := by
  simpa [first,liftLong] using hb.2.1 0

private theorem liftShort_has_leaf (B : Config n (h+1) q) :
    (first (liftShort B)).hasLeaf := by
  simp only [first,liftShort,Fin.cases_zero]
  cases h : B.short 0 <;> simp [h, up2, Arm.hasLeaf]

private theorem alt_has_no_leaf {A : Config n h (q+1)} (hA : first A ≠ .bl) :
    ¬ (first (alt A)).hasLeaf := by
  change ¬ ((alt A).quad 0).hasLeaf
  rw [alt_quad0]
  cases h : first A <;> simp_all [down3, Arm.hasLeaf]


private theorem meet_symm {A B : Config n h q} (hh : A.Meets B) : B.Meets A := by
  obtain ⟨v, ha, hb⟩ := hh
  exact ⟨v, hb, ha⟩

private theorem long_meets {A B : Config n h (q+1)}
    (hnA : first A ≠ .bl) (hnB : first B ≠ .bl)
    (hh : A.Meets B) : (long A).Meets (long B) := by
  obtain ⟨v, hvA, hvB⟩ := hh
  cases v with
  | centre => exact ⟨.centre, hvA, hvB⟩
  | s1 i => exact ⟨(.s1 i), by simpa [Has, long, alt, liftLong, long] using hvA,
      by simpa [Has, long, alt, liftLong, long] using hvB⟩
  | s2 i => exact ⟨(.s2 i), by simpa [Has, long, alt, liftLong, long] using hvA,
      by simpa [Has, long, alt, liftLong, long] using hvB⟩
  | t1 i => exact ⟨(.t1 i.succ), by simpa [Has, long, alt, liftLong, long] using hvA,
      by simpa [Has, long, alt, liftLong, long] using hvB⟩
  | t2 i => exact ⟨(.t2 i.succ), by simpa [Has, long, alt, liftLong, long] using hvA,
      by simpa [Has, long, alt, liftLong, long] using hvB⟩
  | t3 i => exact ⟨(.t3 i.succ), by simpa [Has, long, alt, liftLong, long] using hvA,
      by simpa [Has, long, alt, liftLong, long] using hvB⟩
  | q1 i =>
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j,rfl⟩
    · have hA' : (first A).hasA := hvA
      have hB' : (first B).hasA := hvB
      exact ⟨.t1 0, (show ((long A).triple 0).hasA from by
          rw [long_triple0]
          cases h : first A <;> simp_all [down3, Arm.hasA, Arm.hasB, Arm.hasC, Arm.hasLeaf]),
        (show ((long B).triple 0).hasA from by
          rw [long_triple0]
          cases h : first B <;> simp_all [down3, Arm.hasA, Arm.hasB, Arm.hasC, Arm.hasLeaf])⟩
    · exact ⟨.q1 j, by simpa [Has, long, alt, liftLong, long] using hvA,
        by simpa [Has, long, alt, liftLong, long] using hvB⟩
  | q2 i =>
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j,rfl⟩
    · have hA' : (first A).hasB := hvA
      have hB' : (first B).hasB := hvB
      exact ⟨.t2 0, (show ((long A).triple 0).hasB from by
          rw [long_triple0]
          cases h : first A <;> simp_all [down3, Arm.hasA, Arm.hasB, Arm.hasC, Arm.hasLeaf]),
        (show ((long B).triple 0).hasB from by
          rw [long_triple0]
          cases h : first B <;> simp_all [down3, Arm.hasA, Arm.hasB, Arm.hasC, Arm.hasLeaf])⟩
    · exact ⟨.q2 j, by simpa [Has, long, alt, liftLong, long] using hvA,
        by simpa [Has, long, alt, liftLong, long] using hvB⟩
  | q3 i =>
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j,rfl⟩
    · have hA' : (first A).hasC := hvA
      have hB' : (first B).hasC := hvB
      exact ⟨.t3 0, (show ((long A).triple 0).hasC from by
          rw [long_triple0]
          cases h : first A <;> simp_all [down3, Arm.hasA, Arm.hasB, Arm.hasC, Arm.hasLeaf]),
        (show ((long B).triple 0).hasC from by
          rw [long_triple0]
          cases h : first B <;> simp_all [down3, Arm.hasA, Arm.hasB, Arm.hasC, Arm.hasLeaf])⟩
    · exact ⟨.q3 j, by simpa [Has, long, alt, liftLong, long] using hvA,
        by simpa [Has, long, alt, liftLong, long] using hvB⟩
  | q4 i =>
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j,rfl⟩
    · have hA' : (first A).hasLeaf := hvA
      have hB' : (first B).hasLeaf := hvB
      exact ⟨.t3 0, (show ((long A).triple 0).hasC from by
          rw [long_triple0]
          cases h : first A <;> simp_all [down3, Arm.hasA, Arm.hasB, Arm.hasC, Arm.hasLeaf]),
        (show ((long B).triple 0).hasC from by
          rw [long_triple0]
          cases h : first B <;> simp_all [down3, Arm.hasA, Arm.hasB, Arm.hasC, Arm.hasLeaf])⟩
    · exact ⟨.q4 j, by simpa [Has, long, alt, liftLong, long] using hvA,
        by simpa [Has, long, alt, liftLong, long] using hvB⟩

private theorem short_alt_meets {A B : Config n h (q+1)}
    (hlA : (first A).hasLeaf) (hlB : (first B).hasLeaf) (hn : first B ≠ .bl)
    (hh : A.Meets (alt B)) : (short A).Meets (short B) := by
  obtain ⟨v,hvA,hvB⟩ := hh
  cases v with
  | centre => exact ⟨.centre, hvA, hvB⟩
  | s1 i => exact ⟨(.s1 i.succ), by simpa [Has, short, alt, liftLong, long] using hvA,
      by simpa [Has, short, alt, liftLong, long] using hvB⟩
  | s2 i => exact ⟨(.s2 i.succ), by simpa [Has, short, alt, liftLong, long] using hvA,
      by simpa [Has, short, alt, liftLong, long] using hvB⟩
  | t1 i => exact ⟨(.t1 i), by simpa [Has, short, alt, liftLong, long] using hvA,
      by simpa [Has, short, alt, liftLong, long] using hvB⟩
  | t2 i => exact ⟨(.t2 i), by simpa [Has, short, alt, liftLong, long] using hvA,
      by simpa [Has, short, alt, liftLong, long] using hvB⟩
  | t3 i => exact ⟨(.t3 i), by simpa [Has, short, alt, liftLong, long] using hvA,
      by simpa [Has, short, alt, liftLong, long] using hvB⟩
  | q1 i =>
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j,rfl⟩
    · have hA' : (first A).hasA := hvA
      have hB' : (down3 (first B)).hasA := by simpa [Has] using hvB
      exact ⟨.s1 0, (show ((short A).short 0).hasA from by
          rw [short_short0]
          cases h : first A <;> simp_all [down2, Arm.hasA, Arm.hasLeaf]),
        (show ((short B).short 0).hasA from by
          rw [short_short0]
          cases h : first B <;> simp_all [down2, down3, Arm.hasA, Arm.hasLeaf])⟩
    · exact ⟨.q1 j, by simpa [Has, short, alt, liftLong, long] using hvA,
        by simpa [Has, short, alt, liftLong, long] using hvB⟩
  | q2 i =>
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j,rfl⟩
    · have hB' : (down3 (first B)).hasB := by simpa [Has] using hvB
      cases h : first B <;> simp_all [down3, Arm.hasB, Arm.hasLeaf]
    · exact ⟨.q2 j, by simpa [Has, short, alt, liftLong, long] using hvA,
        by simpa [Has, short, alt, liftLong, long] using hvB⟩
  | q3 i =>
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j,rfl⟩
    · have hA' : (first A).hasC := hvA
      cases h : first A <;> simp_all [Arm.hasC, Arm.hasLeaf]
    · exact ⟨.q3 j, by simpa [Has, short, alt, liftLong, long] using hvA,
        by simpa [Has, short, alt, liftLong, long] using hvB⟩
  | q4 i =>
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j,rfl⟩
    · exact False.elim (alt_has_no_leaf hn hvB)
    · exact ⟨.q4 j, by simpa [Has, short, alt, liftLong, long] using hvA,
        by simpa [Has, short, alt, liftLong, long] using hvB⟩

private def recoverLong (B : Config (n+1) h q) : Config n h (q+1) :=
  ⟨B.centre, B.short, (fun i => B.triple i.succ),
    Fin.cases (if B.triple 0 = .ac then .al else .leaf) B.quad⟩

private theorem recoverLong_long {A : Config n h (q+1)}
    (hL : (first A).hasLeaf) (hn : first A ≠ .bl) : recoverLong (long A) = A := by
  refine config_ext (A := recoverLong (long A)) (B := A) rfl (fun _ => rfl) (fun i => long_triple_succ A i) ?_
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · have hh : (recoverLong (long A)).quad 0 =
        (if down3 (first A) = .ac then .al else .leaf) := by simp [recoverLong]
    rw [hh]
    change (if down3 (first A) = .ac then .al else .leaf) = first A
    cases h : first A <;> simp_all [down3, Arm.hasLeaf]
  · simp [recoverLong, long]

private def longSide (F : Family n h (q+1)) (A : Config n h (q+1)) : Prop :=
  first A ≠ .bl ∧ ((first A).hasLeaf → alt A ∉ F)

private theorem long_inj {F : Family n h (q+1)} {A B : Config n h (q+1)}
    (ha : A ∈ F) (hb : B ∈ F) (ha' : longSide F A) (hb' : longSide F B)
    (he : long A = long B) : A = B := by
  have he' := congrArg liftLong he
  by_cases hlA : (first A).hasLeaf <;> by_cases hlB : (first B).hasLeaf
  · have h := congrArg recoverLong he
    simpa only [recoverLong_long hlA ha'.1, recoverLong_long hlB hb'.1] using h
  · exact False.elim (ha'.2 hlA (show alt A ∈ F from
      (show alt A = B from he'.trans (liftLong_long hlB)) ▸ hb))
  · exact False.elim (hb'.2 hlB (show alt B ∈ F from
      (show alt B = A from he'.symm.trans (liftLong_long hlA)) ▸ ha))
  · simpa only [liftLong_long hlA, liftLong_long hlB] using he'

private theorem shortSide_leaf {F : Family n h (q+1)} {A : Config n h (q+1)}
    (h : ¬ longSide F A) : (first A).hasLeaf := by
  classical
  by_cases hh : first A = .bl
  · simp [hh, Arm.hasLeaf]
  · apply Classical.byContradiction
    intro hn
    exact h ⟨hh, fun hl => False.elim (hn hl)⟩

private theorem shortSide_alt {F : Family n h (q+1)} {A : Config n h (q+1)}
    (h : ¬ longSide F A) (hb : first A ≠ .bl) : alt A ∈ F := by
  classical
  exact Classical.byContradiction (fun hna => h ⟨hb, fun _ => hna⟩)

private theorem short_meets {F : Family n h (q+1)} (hg : Good F r)
    {A B : Config n h (q+1)} (ha : A ∈ F) (hb : B ∈ F)
    (hA : ¬ longSide F A) (hB : ¬ longSide F B) : (short A).Meets (short B) := by
  have hlA := shortSide_leaf hA
  have hlB := shortSide_leaf hB
  by_cases hnB : first B = .bl
  · by_cases hnA : first A = .bl
    · exact ⟨.s2 0, by simp [Has, hnA, down2, Arm.hasB],
        by simp [Has, hnB, down2, Arm.hasB]⟩
    · exact meet_symm (short_alt_meets hlB hlA hnA
        (hg.2.2 B hb (alt A) (shortSide_alt hA hnA)))
  · exact short_alt_meets hlA hlB hnB (hg.2.2 A ha (alt B) (shortSide_alt hB hnB))

private theorem length_select_partition (xs : List α) (p : α → Prop) :
    (select xs p).length + (select xs (fun x => ¬ p x)).length = xs.length := by
  classical
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [select_cons, select_cons]
    by_cases h : p a <;> simp [h] <;> omega

/-- Compress at the last edge of the first four-edge arm, retaining collisions on
  the two-edge side. Both parts remain intersecting, with exact size conservation. -/

theorem step {F : Family n h (q+1)} (hg : Good F r) (_hr : 2 ≤ r) :
    ∃ G : Family (n+1) h q, ∃ H : Family n (h+1) q,
      Good G r ∧ Good H (r-1) ∧ F.length = G.length + H.length := by
  classical
  let GL := select F (longSide F)
  let HS := select F (fun a => ¬ longSide F a)
  refine ⟨GL.map long, HS.map short, ?_, ?_, ?_⟩
  · refine ⟨nodup_map_on _ (nodup_select hg.1 _) ?_, ?_, ?_⟩
    · intro A hA B hB he
      exact long_inj (mem_select.mp hA).1 (mem_select.mp hB).1
        (mem_select.mp hA).2 (mem_select.mp hB).2 he
    · intro B hB
      obtain ⟨A,hA,rfl⟩ := List.mem_map.mp hB
      obtain ⟨hF,hS⟩ := mem_select.mp hA
      exact ⟨long_valid (hg.2.1 A hF).1 hS.1, (long_rank A).trans (hg.2.1 A hF).2⟩
    · intro A hA B hB
      obtain ⟨A',hA',eA⟩ := List.mem_map.mp hA
      obtain ⟨B',hB',eB⟩ := List.mem_map.mp hB
      subst A
      subst B
      obtain ⟨ha,hSa⟩ := mem_select.mp hA'
      obtain ⟨hb,hSb⟩ := mem_select.mp hB'
      exact long_meets hSa.1 hSb.1 (hg.2.2 A' ha B' hb)
  · refine ⟨nodup_map_on _ (nodup_select hg.1 _) ?_, ?_, ?_⟩
    · intro A hA B hB he
      have hi := congrArg liftShort he
      simpa only [liftShort_short (shortSide_leaf (mem_select.mp hA).2),
        liftShort_short (shortSide_leaf (mem_select.mp hB).2)] using hi
    · intro B hB
      obtain ⟨A,hA,rfl⟩ := List.mem_map.mp hB
      obtain ⟨hF,hS⟩ := mem_select.mp hA
      exact ⟨short_valid (hg.2.1 A hF).1, by
        have := short_rank (shortSide_leaf hS)
        have := (hg.2.1 A hF).2
        omega⟩
    · intro A hA B hB
      obtain ⟨A',hA',eA⟩ := List.mem_map.mp hA
      obtain ⟨B',hB',eB⟩ := List.mem_map.mp hB
      subst A
      subst B
      exact short_meets hg (mem_select.mp hA').1 (mem_select.mp hB').1
        (mem_select.mp hA').2 (mem_select.mp hB').2
  · simpa [GL, HS] using (length_select_partition F (longSide F)).symm


theorem star_step (r : Nat) (hr : 2 ≤ r) (j : Fin n) :
    (star r (.t3 j) : Family n h (q+1)).length =
      (star r (.t3 j.succ) : Family (n+1) h q).length +
      (star (r-1) (.t3 j) : Family n (h+1) q).length := by
  classical
  let S : Family n h (q+1) := star r (.t3 j)
  let G := select S (fun A => ¬ (first A).hasLeaf)
  let H := select S (fun A => (first A).hasLeaf)
  have pG : (G.map long).Perm (star r (.t3 j.succ)) := by
    refine perm_of_mem_iff (nodup_map_on long (nodup_select (star_nodup r (.t3 j)) _) ?_)
      (star_nodup r (.t3 j.succ)) ?_
    · intro A hA B hB he
      simpa only [liftLong_long (mem_select.mp hA).2, liftLong_long (mem_select.mp hB).2]
        using congrArg liftLong he
    · intro B
      constructor
      · intro hB
        obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB
        obtain ⟨hS, hn⟩ := mem_select.mp hA
        obtain ⟨hi, hR, hJ⟩ := star_mem.mp hS
        have hbl : first A ≠ .bl := fun h => hn (by simp [h,Arm.hasLeaf])
        exact star_mem.mpr ⟨long_valid hi hbl, (long_rank A).trans hR, by
          simpa only [Has,long_triple_succ] using hJ⟩
      · intro hB
        obtain ⟨hi, hR, hJ⟩ := star_mem.mp hB
        refine List.mem_map.mpr ⟨liftLong B, mem_select.mpr ⟨?_, liftLong_has_no_leaf hi⟩,
          long_liftLong hi⟩
        refine star_mem.mpr ⟨liftLong_valid hi, ?_, ?_⟩
        · rw [← long_rank (liftLong B),long_liftLong hi,hR]
        · simpa only [Has,liftLong] using hJ
  have pH : (H.map short).Perm (star (r-1) (.t3 j)) := by
    refine perm_of_mem_iff (nodup_map_on short (nodup_select (star_nodup r (.t3 j)) _) ?_)
      (star_nodup (r-1) (.t3 j)) ?_
    · intro A hA B hB he
      simpa only [liftShort_short (mem_select.mp hA).2, liftShort_short (mem_select.mp hB).2]
        using congrArg liftShort he
    · intro B
      constructor
      · intro hB
        obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB
        obtain ⟨hS, hl⟩ := mem_select.mp hA
        obtain ⟨hi, hR, hJ⟩ := star_mem.mp hS
        exact star_mem.mpr ⟨short_valid hi, by have := short_rank hl; omega, by
          simpa only [Has,short] using hJ⟩
      · intro hB
        obtain ⟨hi, hR, hJ⟩ := star_mem.mp hB
        refine List.mem_map.mpr ⟨liftShort B, mem_select.mpr ⟨?_, liftShort_has_leaf B⟩,
          short_liftShort hi⟩
        refine star_mem.mpr ⟨liftShort_valid hi, ?_, ?_⟩
        · have hs := short_rank (liftShort_has_leaf B)
          rw [short_liftShort hi] at hs
          omega
        · simpa only [Has,liftShort] using hJ
  have hpart : H.length + G.length = S.length := length_select_partition S (fun A => (first A).hasLeaf)
  have hG := pG.length_eq
  have hH := pH.length_eq
  simp only [List.length_map] at hG hH
  change S.length = _ + _
  omega

end Shortening

theorem shorten_step {F : Family n h (q+1)} (hg : Good F r) (hr : 2 ≤ r) :
    ∃ G : Family (n+1) h q, ∃ H : Family n (h+1) q,
      Good G r ∧ Good H (r-1) ∧ F.length = G.length + H.length :=
  Shortening.step hg hr
 
theorem shorten_star (r : Nat) (hr : 2 ≤ r) (j : Fin n) :
    (star r (.t3 j) : Family n h (q+1)).length =
      (star r (.t3 j.succ) : Family (n+1) h q).length +
      (star (r-1) (.t3 j) : Family n (h+1) q).length :=
  Shortening.star_step r hr j

end Mixed
