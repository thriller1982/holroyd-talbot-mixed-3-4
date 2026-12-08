module

public import Mixed.Projected

@[expose] public section

namespace Mixed
open PairSeat Config

set_option linter.constructorNameAsVariable false

private theorem meets_symm_norm {A B : Config n h 0} (hm : A.Meets B) : B.Meets A := by
  obtain ⟨v,hA,hB⟩ := hm
  exact ⟨v,hB,hA⟩

private def Closed (F : Family n h 0) (eligible : Config n h 0 → Prop) (move : Config n h 0 → Config n h 0) : Prop :=
  ∀ A ∈ F, eligible A → move A ∈ F

private noncomputable def moved (F : Family n h 0) (eligible : Config n h 0 → Prop)
    (move : Config n h 0 → Config n h 0) (A : Config n h 0) : Config n h 0 := by
  classical
  exact if eligible A ∧ move A ∉ F then move A else A

private noncomputable def shrink (F : Family n h 0) (eligible : Config n h 0 → Prop)
    (move : Config n h 0 → Config n h 0) : Family n h 0 := F.map (moved F eligible move)

private theorem shrink_good {F : Family n h 0} {r : Nat} {eligible : Config n h 0 → Prop}
    {move : Config n h 0 → Config n h 0} (hg : Good F r)
    (hinj : ∀ {A B}, eligible A → eligible B → move A = move B → A = B)
    (hproperties : ∀ A ∈ F, eligible A → (move A).Independent ∧ (move A).rank = A.rank)
    (hboth : ∀ A ∈ F, ∀ B ∈ F, eligible A → eligible B → (move A).Meets (move B))
    (hone : ∀ A ∈ F, ∀ B ∈ F, eligible A → (eligible B → move B ∈ F) → (move A).Meets B) :
    Good (shrink F eligible move) r := by
  classical
  refine ⟨nodup_map_on _ hg.1 ?_, ?_, ?_⟩
  · intro A hA B hB he
    simp only [moved] at he
    split at he <;> rename_i ha <;> split at he <;> rename_i hb
    · exact hinj ha.1 hb.1 he
    · exact False.elim (ha.2 (he ▸ hB))
    · exact False.elim (hb.2 (he.symm ▸ hA))
    · exact he
  · intro C hC
    obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hC
    unfold moved
    split
    · rename_i h
      have hh := hproperties A hA h.1
      exact ⟨hh.1, hh.2.trans (hg.2.1 A hA).2⟩
    · exact hg.2.1 A hA
  · intro C hC D hD
    obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hC
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hD
    simp only [moved]
    split <;> rename_i ha <;> split <;> rename_i hb
    · exact hboth A hA B hB ha.1 hb.1
    · exact hone A hA B hB ha.1 (fun h => Classical.byContradiction fun hn => hb ⟨h, hn⟩)
    · exact meets_symm_norm (hone B hB A hA hb.1 (fun h => Classical.byContradiction fun hn => ha ⟨h, hn⟩))
    · exact hg.2.2 A hA B hB

private theorem shrink_length (F : Family n h 0) (eligible : Config n h 0 → Prop)
    (move : Config n h 0 → Config n h 0) : (shrink F eligible move).length = F.length := by
  simp [shrink]

private theorem shrink_progress {F : Family n h 0} {eligible : Config n h 0 → Prop}
    {move : Config n h 0 → Config n h 0} (hn : ¬ Closed F eligible move)
    (w : Config n h 0 → Nat) (h : ∀ A ∈ F, eligible A → w A < w (move A)) :
    total F w < total (shrink F eligible move) w := by
  classical
  rw [shrink, total_map]
  apply total_lt
  · intro A hA
    unfold moved
    split
    · rename_i ht; exact Nat.le_of_lt (h A hA ht.1)
    · exact Nat.le_refl _
  · have hh : ∃ A ∈ F, eligible A ∧ move A ∉ F := by
      apply Classical.byContradiction
      intro he
      apply hn
      intro A hA hE
      exact Classical.byContradiction (fun h => he ⟨A, hA, hE, h⟩)
    obtain ⟨A, hA, he, hm⟩ := hh
    exact ⟨A, hA, by simpa [moved, he, hm] using h A hA he⟩


/-- The two ordinary arm compressions are instances of moving a single vertex. -/
private theorem replacement_shrink_good {F : Family n h 0} {r : Nat} {eligible : Config n h 0 → Prop}
    {move : Config n h 0 → Config n h 0} (hg : Good F r) (src dst : Vertex n h 0)
    (hinj : ∀ {A B}, eligible A → eligible B → move A = move B → A = B)
    (hproperties : ∀ A ∈ F, eligible A → (move A).Independent ∧ (move A).rank = A.rank)
    (hsrc : ∀ A ∈ F, eligible A ↔ A.Has src)
    (hfresh : ∀ A, eligible A → ¬ A.Has dst)
    (hmem : ∀ A, eligible A → ∀ v, (move A).Has v ↔ v = dst ∨ (v ≠ src ∧ A.Has v)) :
    Good (shrink F eligible move) r := by
  apply shrink_good hg hinj hproperties
  · intro A _ B _ ha hb
    exact ⟨dst, (hmem A ha dst).mpr (.inl rfl), (hmem B hb dst).mpr (.inl rfl)⟩
  · intro A hA B hB ha hstay
    by_cases hb : eligible B
    · obtain ⟨v, hAv, hmv⟩ := hg.2.2 A hA (move B) (hstay hb)
      rcases (hmem B hb v).mp hmv with he | hv
      · subst v; exact False.elim (hfresh A ha hAv)
      · exact ⟨v, (hmem A ha v).mpr (.inr ⟨hv.1, hAv⟩), hv.2⟩
    · obtain ⟨v, hAv, hBv⟩ := hg.2.2 A hA B hB
      exact ⟨v, (hmem A ha v).mpr (.inr ⟨fun h => hb ((hsrc B hB).mpr (h ▸ hBv)), hAv⟩), hBv⟩



private abbrev Site (n h : Nat) := Sum (Fin h) (Fin n)
private def getSite (A : Config n h 0) : Site n h → Arm
  | .inl i => A.short i
  | .inr i => A.triple i

private def putSite (A : Config n h 0) (k : Site n h) (a : Arm) : Config n h 0 :=
  match k with | .inl i => A.setShort i a | .inr i => A.setTriple i a

private theorem get_put (A : Config n h 0) (k j : Site n h) (a : Arm) :
    getSite (putSite A k a) j = if j = k then a else getSite A j := by
  cases k <;> cases j <;> simp [getSite, putSite, Config.setShort, Config.setTriple]

private theorem put_rank (A : Config n h 0) (k : Site n h) (a : Arm) :
    (putSite A k a).rank + (getSite A k).size = A.rank + a.size := by
  cases k; exact Config.setShort_rank A _ _
  exact Config.setTriple_rank A _ _

private def putRoot (A : Config n h 0) (b : Bool) : Config n h 0 := { A with centre := b }

private theorem put_centre (A : Config n h 0) (k : Site n h) (a : Arm) :
    (putSite A k a).centre = A.centre := by cases k <;> rfl

private theorem put_data_inj {A B : Config n h 0} (k : Site n h) (a b : Arm)
    (hc : A.centre = B.centre) (hr : a = b → getSite A k = getSite B k)
    (he : ∀ j, getSite (putSite A k a) j = getSite (putSite B k b) j) : A = B := by
  have hh (j : Site n h) : getSite A j = getSite B j := by
    have H := he j
    rw [get_put, get_put] at H
    by_cases hj : j = k
    · subst j; simp at H; exact hr H
    · simpa [hj] using H
  exact Config.eq_of_data hc (fun i => hh (.inl i)) (fun i => hh (.inr i))
    (fun i => Fin.elim0 i)

private def flag (k : Site n h) (a : Arm) : Nat :=
  match k with | .inl _ => if a.hasB then 1 else 0 | .inr _ => if a.hasC then 1 else 0

private def weight (A : Config n h 0) : Nat :=
  total (indices h) (fun i => flag (n := n) (.inl i) (A.short i)) +
  total (indices n) (fun i => flag (h := h) (.inr i) (A.triple i))

private theorem weight_put (A : Config n h 0) (k : Site n h) (a : Arm) :
    weight (putSite A k a) + flag k (getSite A k) = weight A + flag k a := by
  cases k with
  | inl i =>
    have H := total_replace (f := fun j => flag (n := n) (.inl j) ((A.setShort i a).short j))
      (g := fun j => flag (n := n) (.inl j) (A.short j)) (nodup_indices h) (mem_indices i)
      (fun j hj => congrArg (flag (n := n) (.inl j)) (A.setShort_other i j a hj))
    simp only [Config.setShort_at] at H
    simp only [weight,putSite,getSite]
    change total (indices h) (fun j => flag (n := n) (.inl j) ((A.setShort i a).short j)) + total (indices n) (fun j => flag (h := h) (.inr j) (A.triple j)) + _ = _
    omega
  | inr i =>
    have H := total_replace (f := fun j => flag (h := h) (.inr j) ((A.setTriple i a).triple j))
      (g := fun j => flag (h := h) (.inr j) (A.triple j)) (nodup_indices n) (mem_indices i)
      (fun j hj => congrArg (flag (h := h) (.inr j)) (A.setTriple_other i j a hj))
    simp only [Config.setTriple_at] at H
    simp only [weight,putSite,getSite]
    change total (indices h) (fun j => flag (n := n) (.inl j) (A.short j)) + total (indices n) (fun j => flag (h := h) (.inr j) ((A.setTriple i a).triple j)) + _ = _
    omega

private def nearV (k : Site n h) : Vertex n h 0 :=
  match k with | .inl i => .s1 i | .inr i => .t2 i

private def farV (k : Site n h) : Vertex n h 0 :=
  match k with | .inl i => .s2 i | .inr i => .t3 i

private def nearOld (k : Site n h) : Arm := match k with | .inl _ => .a | .inr _ => .b
private def nearNew (k : Site n h) : Arm := match k with | .inl _ => .b | .inr _ => .c
private def nearMove (k : Site n h) (A : Config n h 0) := putSite A k (nearNew k)

private theorem near_eligible (A : Config n h 0) (hi : A.Independent) (k : Site n h) :
    getSite A k = nearOld k ↔ A.Has (nearV k) := by
  cases k with
  | inl i =>
    have hh := hi.1 i
    cases he : A.short i <;>
      simp_all [getSite,nearV,nearOld,Config.Has,Arm.hasA,Arm.hasC,Arm.hasLeaf]
  | inr i =>
    have hh := hi.2.1 i
    cases he : A.triple i <;>
      simp_all [getSite,nearV,nearOld,Config.Has,Arm.hasB,Arm.hasLeaf]

private theorem near_fresh (k : Site n h) (A : Config n h 0)
    (he : getSite A k = nearOld k) : ¬ A.Has (farV k) := by
  cases k <;> simp_all [getSite,farV,nearOld,Config.Has,Arm.hasB,Arm.hasC]

private theorem near_mem (k : Site n h) (A : Config n h 0)
    (he : getSite A k = nearOld k) (v : Vertex n h 0) :
    (nearMove k A).Has v ↔ v = farV k ∨ (v ≠ nearV k ∧ A.Has v) := by
  cases k <;> cases v <;>
    simp_all [nearMove,putSite,getSite,farV,nearV,nearOld,nearNew,Config.Has,
      Config.setShort,Config.setTriple,Arm.hasA,Arm.hasB,Arm.hasC] <;>
    first | rename_i i j; by_cases eq : j = i <;>
      simp_all [Arm.hasA,Arm.hasB,Arm.hasC] <;> first | contradiction | split at * <;> simp_all [Arm.hasA,Arm.hasB,Arm.hasC] | exact Fin.elim0 _ | (rcases HB with H | H; simp_all [Arm.hasA,Arm.hasB,Arm.hasC])

private theorem near_valid (k : Site n h) (A : Config n h 0)
    (he : getSite A k = nearOld k) (hi : A.Independent) :
    (nearMove k A).Independent ∧ (nearMove k A).rank = A.rank := by
  have hr := put_rank A k (nearNew k)
  rw [he] at hr
  constructor
  · cases k with
    | inl i =>
      refine ⟨?_,hi.2.1,?_⟩
      · intro j; by_cases e : j = i
        · subst j; simp [nearMove,putSite,nearNew,Arm.hasC,Arm.hasLeaf]
        · simpa [nearMove,putSite,nearNew,e] using hi.1 j
      · intro H; obtain ⟨ha,hb,hq⟩ := hi.2.2 H
        refine ⟨?_,hb,hq⟩
        intro j; by_cases e : j = i
        · subst j; simp [nearMove,putSite,nearNew,Arm.hasA]
        · simpa [nearMove,putSite,nearNew,e] using ha j
    | inr i =>
      refine ⟨hi.1,?_,?_⟩
      · intro j; by_cases e : j = i
        · subst j; simp [nearMove,putSite,nearNew,Arm.hasLeaf]
        · simpa [nearMove,putSite,nearNew,e] using hi.2.1 j
      · intro H; obtain ⟨ha,hb,hq⟩ := hi.2.2 H
        refine ⟨ha,?_,hq⟩
        intro j; by_cases e : j = i
        · subst j; simp [nearMove,putSite,nearNew,Arm.hasA]
        · simpa [nearMove,putSite,nearNew,e] using hb j
  · unfold nearMove
    cases k <;> simp only [nearOld,nearNew,Arm.size] at hr ⊢ <;> omega

private theorem near_inj (k : Site n h) (A B : Config n h 0)
    (ha : getSite A k = nearOld k) (hb : getSite B k = nearOld k)
    (he : nearMove k A = nearMove k B) : A = B := by
  apply put_data_inj k (nearNew k) (nearNew k)
  · simpa only [nearMove,put_centre] using congrArg Config.centre he
  · exact fun _ => ha.trans hb.symm
  · exact fun j => congrArg (fun D => getSite D j) he

private theorem near_progress (k : Site n h) (A : Config n h 0)
    (he : getSite A k = nearOld k) : weight (nearMove k A) = weight A + 1 := by
  have H := weight_put A k (nearNew k)
  rw [he] at H
  cases k <;> simpa [nearMove,nearOld,nearNew,flag,Arm.hasB,Arm.hasC] using H


private def rootEligible (k : Site n h) (A : Config n h 0) : Prop :=
  A.centre = true ∧ (getSite A k = .empty ∨
    match k with | .inl _ => False | .inr _ => getSite A k = .b)

private def rootTarget (k : Site n h) (a : Arm) : Arm :=
  match k with
  | .inl _ => .b
  | .inr _ => if a = .b then .ac else .c

private def rootMove (k : Site n h) (A : Config n h 0) : Config n h 0 :=
  putRoot (putSite A k (rootTarget k (getSite A k))) false

private theorem flags_root (A : Config n h 0) (k : Site n h) (he : rootEligible k A) :
    flag k (getSite A k) = 0 ∧ flag k (rootTarget k (getSite A k)) = 1 ∧
    (rootTarget k (getSite A k)).size = (getSite A k).size + 1 := by
  cases k <;> rcases he.2 with H | H <;>
    simp_all [flag,rootTarget,Arm.hasB,Arm.hasC,Arm.size]

private theorem root_progress (k : Site n h) (A : Config n h 0)
    (he : rootEligible k A) : weight (rootMove k A) = weight A + 1 := by
  have H := weight_put A k (rootTarget k (getSite A k))
  obtain ⟨ha,hb,_⟩ := flags_root A k he
  rw [ha,hb,Nat.add_zero] at H
  exact H

private theorem root_inj (k : Site n h) (A B : Config n h 0)
    (ha : rootEligible k A) (hb : rootEligible k B) (he : rootMove k A = rootMove k B) : A = B := by
  apply put_data_inj k (rootTarget k (getSite A k)) (rootTarget k (getSite B k))
  · exact ha.1.trans hb.1.symm
  · intro ht
    cases k <;> rcases ha.2 with H | H <;> rcases hb.2 with K | K <;>
      simp_all [rootTarget]
  · intro j
    have H := congrArg (fun D => getSite D j) he; cases j <;> exact H

private theorem root_valid (k : Site n h) (A : Config n h 0)
    (he : rootEligible k A) (hi : A.Independent) :
    (rootMove k A).Independent ∧ (rootMove k A).rank = A.rank := by
  have hr := put_rank A k (rootTarget k (getSite A k))
  rw [(flags_root A k he).2.2] at hr
  have hroot : (rootMove k A).rank + 1 =
      (putSite A k (rootTarget k (getSite A k))).rank := by
    unfold Config.rank
    simp only [rootMove, putRoot, put_centre, he.1, Bool.toNat]; simp
    omega
  constructor
  · cases k with
    | inl i =>
      refine ⟨?_,hi.2.1,by simp [rootMove,putRoot]⟩
      intro j
      by_cases hj : j = i
      · subst j; simp [rootMove,putRoot,putSite,rootTarget,Arm.hasC,Arm.hasLeaf]
      · simpa [rootMove,putRoot,putSite,hj] using hi.1 j
    | inr i =>
      refine ⟨hi.1,?_,by simp [rootMove,putRoot]⟩
      intro j
      by_cases hj : j = i
      · subst j; simp [rootMove,putRoot,putSite,rootTarget]; split <;> decide
      · simpa [rootMove,putRoot,putSite,hj] using hi.2.1 j
  · omega

private theorem root_far (k : Site n h) (A : Config n h 0) :
    (rootMove k A).Has (farV k) := by
  cases k with
  | inl i => simp [rootMove,putRoot,putSite,rootTarget,farV,Config.Has,Arm.hasB]
  | inr i =>
    by_cases H : A.triple i = .b <;>
      simp [rootMove,putRoot,putSite,getSite,rootTarget,farV,Config.Has,Arm.hasC,H]
private theorem root_mem_keep (k : Site n h) (A : Config n h 0)
    (he : rootEligible k A) (v : Vertex n h 0) (hC : v ≠ .centre) (hN : v ≠ nearV k)
    (hv : A.Has v) : (rootMove k A).Has v := by
  have HA := he.2
  cases k <;> cases v <;>
    simp_all [rootMove,putRoot,putSite,rootTarget,nearV,getSite,Config.Has,Config.setShort,Config.setTriple,Arm.hasA,Arm.hasB,Arm.hasC] <;>
    first | rename_i i j; by_cases eq : j = i <;>
      simp_all [Arm.hasA,Arm.hasB,Arm.hasC] <;> first | contradiction | split at * <;> simp_all [Arm.hasA,Arm.hasB,Arm.hasC] | exact Fin.elim0 _ | (rcases HB with H | H; simp_all [Arm.hasA,Arm.hasB,Arm.hasC])

private theorem root_source_fresh (k : Site n h) (A B : Config n h 0)
    (ha : rootEligible k A) (hb : rootEligible k B) (v : Vertex n h 0)
    (hAv : A.Has v) (hBv : (rootMove k B).Has v) :
    v ≠ .centre ∧ v ≠ nearV k ∧ B.Has v := by
  have HA := ha.2; have HB := hb.2
  cases k <;> cases v <;>
    simp_all [rootMove,putRoot,putSite,rootTarget,nearV,getSite,Config.Has,Config.setShort,Config.setTriple,Arm.hasA,Arm.hasB,Arm.hasC] <;>
    first | rename_i i j; by_cases eq : j = i <;>
      simp_all [Arm.hasA,Arm.hasB,Arm.hasC] <;> first | contradiction | split at * <;> simp_all [Arm.hasA,Arm.hasB,Arm.hasC] | exact Fin.elim0 _ | (rcases HB with H | H; simp_all [Arm.hasA,Arm.hasB,Arm.hasC])


  all_goals rcases HB with H | H <;> simp_all [Arm.hasA,Arm.hasB,Arm.hasC]

private def NearStable (F : Family n h 0) : Prop :=
  ∀ k : Site n h, Closed F (fun A => getSite A k = nearOld k) (nearMove k)

private def RootStable (F : Family n h 0) : Prop :=
  ∀ k : Site n h, Closed F (rootEligible k) (rootMove k)

private theorem shrink_near (k : Site n h) (hg : Good F r) :
    Good (shrink F (fun A => getSite A k = nearOld k) (nearMove k)) r :=
  replacement_shrink_good hg (nearV k) (farV k) (fun ha hb => near_inj k _ _ ha hb)
    (fun A hA he => near_valid k A he (hg.2.1 A hA).1)
    (fun A hA => near_eligible A (hg.2.1 A hA).1 k) (near_fresh k) (near_mem k)

private theorem shrink_root (k : Site n h) {F : Family n h 0}
    (hg : Good F r) (hs : NearStable F) :
    Good (shrink F (rootEligible k) (rootMove k)) r := by
  apply shrink_good hg (fun ha hb => root_inj k _ _ ha hb)
    (fun A hA ha => root_valid k A ha (hg.2.1 A hA).1)
  · intro A _ B _ _ _
    exact ⟨farV k, root_far k A, root_far k B⟩
  · intro A hA B hB ha hstay
    by_cases hFar : B.Has (farV k)
    · exact ⟨farV k,root_far k A,hFar⟩
    by_cases hBC : B.centre = true
    · have hBE : rootEligible k B := by
        refine ⟨hBC,?_⟩
        cases k with
        | inl i =>
          have hv := (hg.2.1 B hB).1.1 i
          have hr := ((hg.2.1 B hB).1.2.2 hBC).1 i
          cases he : B.short i <;>
            simp_all [farV,getSite,Config.Has,Arm.hasA,Arm.hasB,Arm.hasC,Arm.hasLeaf]
        | inr i =>
          have hv := (hg.2.1 B hB).1.2.1 i
          have hr := ((hg.2.1 B hB).1.2.2 hBC).2.1 i
          cases he : B.triple i <;>
            simp_all [farV,getSite,Config.Has,Arm.hasA,Arm.hasC,Arm.hasLeaf]
      obtain ⟨v,hvA,hvB⟩ := hg.2.2 A hA (rootMove k B) (hstay hBE)
      obtain ⟨hvN,hvC,hvB'⟩ := root_source_fresh k A B ha hBE v hvA hvB
      exact ⟨v,root_mem_keep k A ha v hvN hvC hvA,hvB'⟩
    · by_cases hBN : B.Has (nearV k)
      · have hb := (near_eligible B (hg.2.1 B hB).1 k).mpr hBN
        obtain ⟨v,hvA,hvB⟩ := hg.2.2 A hA (nearMove k B) (hs k B hB hb)
        rcases (near_mem k B hb v).mp hvB with H | ⟨H,hvB'⟩
        · subst v
          have hf := (flags_root A k ha).1
          cases k with
          | inl i =>
            have hm : (A.short i).hasB := by simpa [farV, Config.Has] using hvA
            simp [flag, getSite, hm] at hf
          | inr i =>
            have hm : (A.triple i).hasC := by simpa [farV, Config.Has] using hvA
            simp [flag, getSite, hm] at hf
        · exact ⟨v,root_mem_keep k A ha v (fun he => hBC (by subst v; exact hvB')) H hvA,hvB'⟩
      · obtain ⟨v,hvA,hvB⟩ := hg.2.2 A hA B hB
        exact ⟨v,root_mem_keep k A ha v (fun he => hBC (by subst v; exact hvB)) (fun he => hBN (he ▸ hvB)) hvA,hvB⟩

private theorem weight_bound (A : Config n h 0) : weight A ≤ h+n := by
  have H (k : Site n h) (a : Arm) : flag k a ≤ 1 := by cases k <;> cases a <;> simp [flag,Arm.hasB,Arm.hasC]
  have hs := total_mono (xs := indices h) (f := fun i => flag (n := n) (.inl i) (A.short i))
    (g := fun _ => 1) (fun i _ => H (.inl i) _)
  have ht := total_mono (xs := indices n) (f := fun i => flag (h := h) (.inr i) (A.triple i))
    (g := fun _ => 1) (fun i _ => H (.inr i) _)
  simp [total_const] at hs ht
  exact Nat.add_le_add hs ht

private theorem stable_family {F : Family n h 0} (hg : Good F r) :
    ∃ G : Family n h 0, Good G r ∧ G.length = F.length ∧ NearStable G ∧ RootStable G := by
  classical
  have work (b : Nat) (G : Family n h 0) (hG : Good G r)
    (hB : G.length * (h+n) - total G weight = b) :
    ∃ H : Family n h 0, Good H r ∧ H.length = G.length ∧ NearStable H ∧ RootStable H := by
    induction b using Nat.strongRecOn generalizing G with
    | ind b ih =>
      have advance (elig : Config n h 0 → Prop) (mv : Config n h 0 → Config n h 0)
          (hN : ¬ Closed G elig mv) (hGood : Good (shrink G elig mv) r)
          (hW : ∀ A ∈ G, elig A → weight A < weight (mv A)) :
          ∃ H : Family n h 0, Good H r ∧ H.length = G.length ∧ NearStable H ∧ RootStable H := by
        have hInc := shrink_progress hN weight hW
        have hL := shrink_length G elig mv
        have hUpper := total_mono (xs := shrink G elig mv) (f := weight) (g := fun _ => h+n)
          (fun A _ => weight_bound A)
        rw [total_const,hL] at hUpper
        have hLt : (shrink G elig mv).length * (h+n) - total (shrink G elig mv) weight < b := by
          rw [hL]; omega
        obtain ⟨W,hWG,hWL,hWN,hWR⟩ := ih _ hLt _ hGood rfl
        exact ⟨W,hWG,hWL.trans hL,hWN,hWR⟩
      by_cases hS : NearStable G
      · by_cases hR : RootStable G
        · exact ⟨G,hG,rfl,hS,hR⟩
        · have hh : ∃ k : Site n h, ¬ Closed G (rootEligible k) (rootMove k) :=
            Classical.byContradiction fun H => hR (fun k => Classical.byContradiction fun Hk => H ⟨k,Hk⟩)
          obtain ⟨k,hk⟩ := hh
          exact advance _ _ hk (shrink_root k hG hS) (fun A _ hh => by rw [root_progress k A hh]; omega)
      · have hh : ∃ k : Site n h, ¬ Closed G (fun A => getSite A k = nearOld k) (nearMove k) :=
          Classical.byContradiction fun H => hS (fun k => Classical.byContradiction fun Hk => H ⟨k,Hk⟩)
        obtain ⟨k,hk⟩ := hh
        exact advance _ _ hk (shrink_near k hG) (fun A _ hh => by rw [near_progress k A hh]; omega)
  exact work _ F hg rfl


private def Keep (v : Vertex n h 0) : Prop :=
  match v with | .centre | .s1 _ => False | _ => True

private def Rough (A B : Config n h 0) : Prop :=
  ∃ v, Keep v ∧ A.Has v ∧ B.Has v

private theorem short_no_double (A : Config n h 0) (i : Fin h) :
    A.Has (.s1 i) → ¬ A.Has (.s2 i) := by
  cases h : A.short i <;> simp [h,Config.Has,Arm.hasA,Arm.hasB]

private theorem clear_shorts {F : Family n h 0} (hg : Good F r)
    (hs : NearStable F) (B : Config n h 0) (xs : List (Fin h)) {A : Config n h 0}
    (hA : A ∈ F) (hn : ¬ Rough A B) :
    ∃ C ∈ F, C.centre = A.centre ∧ ¬ Rough C B ∧
      (∀ j, C.Has (.s1 j) → A.Has (.s1 j)) ∧
      ∀ j ∈ xs, ¬ (C.Has (.s1 j) ∧ B.Has (.s1 j)) := by
  induction xs generalizing A with
  | nil => exact ⟨A,hA,rfl,hn,fun _ => id,by simp⟩
  | cons i xs ih =>
    by_cases H : A.Has (.s1 i) ∧ B.Has (.s1 i)
    · let k : Site n h := .inl i
      have he := (near_eligible A (hg.2.1 A hA).1 k).mpr H.1
      let A' := nearMove k A
      have ha' : A' ∈ F := hs k A hA he
      have mem (v) : A'.Has v ↔ v = .s2 i ∨ (v ≠ .s1 i ∧ A.Has v) := near_mem k A he v
      have hh : ¬ Rough A' B := by
        rintro ⟨v,hv,hvA,hvB⟩
        rcases (mem v).mp hvA with e | ⟨_,hp⟩
        · subst v; exact short_no_double B i H.2 hvB
        · exact hn ⟨v,hv,hp,hvB⟩
      have sub (j) (hj : A'.Has (.s1 j)) : A.Has (.s1 j) := by
        rcases (mem (.s1 j)).mp hj with h | h
        · contradiction
        · exact h.2
      obtain ⟨C,hC,hc,hR,hsub,hX⟩ := ih ha' hh
      refine ⟨C,hC,hc.trans (put_centre A k (nearNew k)),hR,fun j hj => sub j (hsub j hj),?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with eq | hj
      · subst j
        intro hh; have hv := (mem (.s1 i)).mp (hsub i hh.1)
        rcases hv with hf | hv
        · contradiction
        · exact hv.1 rfl
      · exact hX j hj
    · obtain ⟨C,hC,hc,hR,hsub,hX⟩ := ih hA hn
      refine ⟨C,hC,hc,hR,hsub,?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with eq | hj
      · subst j; exact fun h => H ⟨hsub i h.1,h.2⟩
      · exact hX j hj

private theorem rooted_empty_common {A B : Config n h 0} (hn : 2*r ≤ n+1)
    (hA : A.rank = r) (hB : B.rank = r) (hcA : A.centre = true) (hcB : B.centre = true) :
    ∃ i, A.triple i = .empty ∧ B.triple i = .empty := by
  classical
  apply Classical.byContradiction; intro hnE
  have H (i : Fin n) : 1 ≤ (A.triple i).size + (B.triple i).size := by
    have H' := fun a b => hnE ⟨i,a,b⟩
    cases ea : A.triple i <;> cases eb : B.triple i <;> simp_all [Arm.size]
  have hcount : n ≤ total (indices n) (fun i => (A.triple i).size) +
      total (indices n) (fun i => (B.triple i).size) := by
    rw [← total_add]
    simpa [total_const] using (total_mono (xs := indices n) (f := fun _ => 1)
      (g := fun i => (A.triple i).size + (B.triple i).size) (fun i _ => H i))
  simp [Config.rank,hcA,hcB] at hA hB
  omega

private theorem stable_rough {F : Family n h 0} (hg : Good F r) (hn : 2*r ≤ n+1)
    (hs : NearStable F) (hr : RootStable F) :
    ∀ A ∈ F, ∀ B ∈ F, Rough A B := by
  intro A hA B hB
  classical
  apply Classical.byContradiction; intro hN
  obtain ⟨C,hC,_,hNc,_,hShort⟩ := clear_shorts hg hs B (indices h) hA hN
  have onlyCentre (v : Vertex n h 0) (hvC : C.Has v) (hvB : B.Has v) : v = .centre := by
    cases v with
    | centre => rfl
    | s1 i => exact False.elim (hShort i (mem_indices i) ⟨hvC,hvB⟩)
    | s2 i => exact False.elim (hNc ⟨.s2 i,True.intro,hvC,hvB⟩)
    | t1 i => exact False.elim (hNc ⟨.t1 i,True.intro,hvC,hvB⟩)
    | t2 i => exact False.elim (hNc ⟨.t2 i,True.intro,hvC,hvB⟩)
    | t3 i => exact False.elim (hNc ⟨.t3 i,True.intro,hvC,hvB⟩)
    | q1 i | q2 i | q3 i | q4 i => exact Fin.elim0 i
  obtain ⟨v,hc,hb⟩ := hg.2.2 C hC B hB
  obtain rfl := onlyCentre v hc hb
  obtain ⟨i,hEi,hBi⟩ := rooted_empty_common hn (hg.2.1 C hC).2 (hg.2.1 B hB).2 hc hb
  let k : Site n h := .inr i
  have he : rootEligible k C := ⟨hc,.inl hEi⟩
  obtain ⟨w,hwD,hwB⟩ := hg.2.2 (rootMove k C) (hr k C hC he) B hB
  have impossible (vv : Vertex n h 0) (hn : vv ≠ .centre) (hV : C.Has vv) (hW : B.Has vv) : False :=
    hn (onlyCentre vv hV hW)
  cases w with
  | centre => exact Bool.noConfusion hwD
  | s1 j => exact impossible (.s1 j) (by intro h; contradiction) hwD hwB
  | s2 j => exact impossible (.s2 j) (by intro h; contradiction) hwD hwB
  | t1 j =>
    by_cases H : j = i
    · subst j; simp [Config.Has,hBi,Arm.hasA] at hwB
    · exact impossible (.t1 j) (by intro h; contradiction)
        (by simpa [k,rootMove,putRoot,putSite,Config.Has,H] using hwD) hwB
  | t2 j =>
    by_cases H : j = i
    · subst j; simp [Config.Has,hBi,Arm.hasB] at hwB
    · exact impossible (.t2 j) (by intro h; contradiction)
        (by simpa [k,rootMove,putRoot,putSite,Config.Has,H] using hwD) hwB
  | t3 j =>
    by_cases H : j = i
    · subst j; simp [Config.Has,hBi,Arm.hasC] at hwB
    · exact impossible (.t3 j) (by intro h; contradiction)
        (by simpa [k,rootMove,putRoot,putSite,Config.Has,H] using hwD) hwB
  | q1 j | q2 j | q3 j | q4 j => exact Fin.elim0 j

private def RawArm (a b : Arm) : Prop :=
  (a.hasA ∧ b.hasA) ∨ (a.hasB ∧ b.hasB) ∨ (a.hasC ∧ b.hasC)

private def CleanArm (p q : Bool) (a b : Arm) : Prop :=
  ((projectArm p a).hasA ∧ (projectArm q b).hasA) ∨ (a.hasC ∧ b.hasC)

private def ProjPair (t : Nat) (A B : Config n h 0) : Prop :=
  (∃ i : Fin h, A.Has (.s2 i) ∧ B.Has (.s2 i)) ∨
  ∃ i : Fin n, if i.val < t then CleanArm A.centre B.centre (A.triple i) (B.triple i)
    else RawArm (A.triple i) (B.triple i)

private theorem rough_proj {A B : Config n h 0} (H : Rough A B) : ProjPair 0 A B := by
  obtain ⟨v,hv,ha,hb⟩ := H
  cases v with
  | centre | s1 _ => exact False.elim hv
  | s2 i => exact .inl ⟨i,ha,hb⟩
  | t1 i => exact .inr ⟨i, by simp [RawArm]; exact .inl ⟨ha,hb⟩⟩
  | t2 i => exact .inr ⟨i, by simp [RawArm]; exact .inr (.inl ⟨ha,hb⟩)⟩
  | t3 i => exact .inr ⟨i, by simp [RawArm]; exact .inr (.inr ⟨ha,hb⟩)⟩
  | q1 i | q2 i | q3 i | q4 i => exact Fin.elim0 i

private theorem proj_final {A B : Config n h 0} (H : ProjPair n A B) : (project A).Meets (project B) := by
  rcases H with ⟨i,ha,hb⟩ | ⟨i,hh⟩
  · exact .inr ⟨i,(project_single_iff _ _).mpr ha,(project_single_iff _ _).mpr hb⟩
  · have H : CleanArm A.centre B.centre (A.triple i) (B.triple i) := by simpa [i.isLt] using hh
    rcases H with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · exact .inl ⟨PairSeat.Vertex.a i,ha,hb⟩
    · exact .inl ⟨PairSeat.Vertex.leaf i,(project_leaf_iff _ _).mpr ha,(project_leaf_iff _ _).mpr hb⟩

private def swapEligible (i : Fin n) (A : Config n h 0) : Prop :=
  A.centre = false ∧ A.triple i = .b
private def swapMove (i : Fin n) (A : Config n h 0) : Config n h 0 := A.setTriple i .a

private theorem swap_valid (i : Fin n) (A : Config n h 0) (he : swapEligible i A)
    (hi : A.Independent) : (swapMove i A).Independent ∧ (swapMove i A).rank = A.rank := by
  refine ⟨⟨hi.1,?_,?_⟩,?_⟩
  · intro j; by_cases h : j=i
    · subst j; simp [swapMove,Arm.hasLeaf]
    · simpa [swapMove,h] using hi.2.1 j
  · simp [swapMove,Config.setTriple,he.1]
  · have H := A.setTriple_rank i .a
    rw [he.2] at H
    exact Nat.add_right_cancel H

private theorem swap_inj (i : Fin n) (A B : Config n h 0) (ha : swapEligible i A)
    (hb : swapEligible i B) (he : swapMove i A = swapMove i B) : A = B := by
  exact put_data_inj (.inr i) .a .a (ha.1.trans hb.1.symm)
    (fun _ => ha.2.trans hb.2.symm) (fun j => congrArg (fun D => getSite D j) he)

private theorem moved_swap_fields (F : Family n h 0) (i : Fin n) (A : Config n h 0) :
    (moved F (swapEligible i) (swapMove i) A).centre = A.centre ∧
    (moved F (swapEligible i) (swapMove i) A).short = A.short ∧
    ∀ j, j ≠ i → (moved F (swapEligible i) (swapMove i) A).triple j = A.triple j := by
  classical
  unfold moved
  split
  · exact ⟨rfl,rfl,fun _ hj => Config.setTriple_other A i _ _ hj⟩
  · exact ⟨rfl,rfl,fun _ _ => rfl⟩

private theorem swap_local (i : Fin n) {A B : Config n h 0}
    (hA : A.Independent) (hB : B.Independent)
    (x y : Arm) (hx : x = A.triple i ∨ (swapEligible i A ∧ x = .a))
    (hy : y = B.triple i ∨ (swapEligible i B ∧ y = .a))
    (H : RawArm (A.triple i) (B.triple i)) :
    CleanArm A.centre B.centre x y ∨
      (swapEligible i A ∧ x = .b ∧ B.triple i = .b) ∨
      (swapEligible i B ∧ y = .b ∧ A.triple i = .b) := by
  have fromA {Z : Config n h 0} (hz : Z.Independent) {s : Arm}
      (hm : s = Z.triple i ∨ (swapEligible i Z ∧ s = .a)) (hh : (Z.triple i).hasA) :
      (projectArm Z.centre s).hasA := by
    have H : ¬ Z.centre = true := fun h => (hz.2.2 h).2.1 i hh
    have Hc := Bool.eq_false_iff.mpr H
    rcases hm with hs | ⟨he,hs⟩
    · simpa [Hc,hs] using hh
    · simp [Hc,hs,projectArm,PairSeat.Arm.hasA]
  have fromC {Z : Config n h 0} {s : Arm}
      (hm : s = Z.triple i ∨ (swapEligible i Z ∧ s = .a)) (hh : (Z.triple i).hasC) : s.hasC := by
    rcases hm with rfl | ⟨he,rfl⟩
    · exact hh
    · simp [he.2,Arm.hasC] at hh
  have fromB {Z : Config n h 0} (hz : Z.Independent) {s : Arm}
      (hm : s = Z.triple i ∨ (swapEligible i Z ∧ s = .a)) (hh : (Z.triple i).hasB) :
      Z.triple i = .b ∧ ((projectArm Z.centre s).hasA ∨ (swapEligible i Z ∧ s = .b)) := by
    have hL := hz.2.1 i
    have he : Z.triple i = .b := by
      cases h : Z.triple i <;> simp_all [Arm.hasB,Arm.hasLeaf]
    refine ⟨he,?_⟩
    rcases hm with hs | ⟨hf,hs⟩
    · cases hc : Z.centre
      · exact .inr ⟨⟨hc,he⟩,hs.trans he⟩
      · exact .inl (by simp [hc,hs,he,projectArm,PairSeat.Arm.hasA])
    · exact .inl (by simp [hf.1,hs,projectArm,PairSeat.Arm.hasA])
  rcases H with ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩
  · exact .inl (.inl ⟨fromA hA hx ha, fromA hB hy hb⟩)
  · obtain ⟨ha,la | ea⟩ := fromB hA hx ha
    · obtain ⟨hb,lb | eb⟩ := fromB hB hy hb
      · exact .inl (.inl ⟨la,lb⟩)
      · exact .inr (.inr ⟨eb.1,eb.2,ha⟩)
    · exact .inr (.inl ⟨ea.1,ea.2,(fromB hB hy hb).1⟩)
  · exact .inl (.inr ⟨fromC hx ha,fromC hy hb⟩)

private theorem advance_projection {F : Family n h 0} {r : Nat} (i : Fin n)
    (hND : F.Nodup) (hI : ∀ A ∈ F, A.Independent ∧ A.rank = r)
    (hP : ∀ A ∈ F, ∀ B ∈ F, ProjPair i.val A B) :
    ∃ G : Family n h 0, G.Nodup ∧ (∀ A ∈ G, A.Independent ∧ A.rank = r) ∧
      G.length = F.length ∧ (∀ A ∈ G, ∀ B ∈ G, ProjPair (i.val+1) A B) := by
  classical
  let G := shrink F (swapEligible i) (swapMove i)
  refine ⟨G,nodup_map_on _ hND ?_,?_,shrink_length _ _ _,?_⟩
  · intro A hA B hB he
    simp only [moved] at he
    split at he <;> rename_i ha <;> split at he <;> rename_i hb
    · exact swap_inj i A B ha.1 hb.1 he
    · exact False.elim (ha.2 (he ▸ hB))
    · exact False.elim (hb.2 (he.symm ▸ hA))
    · exact he
  · intro C hC
    obtain ⟨A,hA,rfl⟩ := List.mem_map.mp hC
    unfold moved
    split
    · rename_i H
      obtain ⟨hi,hr⟩ := swap_valid i A H.1 (hI A hA).1
      exact ⟨hi,hr.trans (hI A hA).2⟩
    · exact hI A hA
  · intro C hC D hD
    obtain ⟨A,hA,rfl⟩ := List.mem_map.mp hC
    obtain ⟨B,hB,rfl⟩ := List.mem_map.mp hD
    let C := moved F (swapEligible i) (swapMove i) A
    let D := moved F (swapEligible i) (swapMove i) B
    change ProjPair (i.val+1) C D
    obtain ⟨ca,sa,ta⟩ := moved_swap_fields F i A
    obtain ⟨cb,sb,tb⟩ := moved_swap_fields F i B
    change C.centre = A.centre at ca
    change D.centre = B.centre at cb
    change C.short = A.short at sa
    change D.short = B.short at sb
    have old_only (Z W : Config n h 0) (hz : Z.centre = A.centre) (hw : W.centre = B.centre)
        (sz : Z.short = A.short) (sw : W.short = B.short)
        (tz : ∀ j : Fin n, j ≠ i → Z.triple j = A.triple j)
        (tw : ∀ j : Fin n, j ≠ i → W.triple j = B.triple j)
        (hNeg : ¬ ProjPair (i.val+1) C D) (hOld : ProjPair i.val Z W) :
        RawArm (Z.triple i) (W.triple i) := by
      rcases hOld with ⟨j,hz',hw'⟩ | ⟨j,q⟩
      · exact False.elim (hNeg (.inl ⟨j,by simpa [Config.Has,sa,sz] using hz',
          by simpa [Config.Has,sb,sw] using hw'⟩))
      · by_cases hi : j = i
        · subst j; simpa using q
        · exfalso; apply hNeg; refine .inr ⟨j,?_⟩
          rw [ta j hi,tb j hi,ca,cb]
          rw [tz j hi,tw j hi,hz,hw] at q
          have hv : j.val ≠ i.val := fun h => hi (Fin.ext h)
          have hh : j.val < i.val+1 ↔ j.val < i.val := by omega
          by_cases hlt : j.val < i.val
          · simpa only [if_pos (hh.mpr hlt)] using (by simpa only [if_pos hlt] using q :
                CleanArm A.centre B.centre (A.triple j) (B.triple j))
          · simpa only [if_neg (fun H => hlt (hh.mp H))] using (by simpa only [if_neg hlt] using q :
                RawArm (A.triple j) (B.triple j))
    have localForm (Z : Config n h 0) :
        (moved F (swapEligible i) (swapMove i) Z).triple i = Z.triple i ∨
        (swapEligible i Z ∧ (moved F (swapEligible i) (swapMove i) Z).triple i = .a) := by
      unfold moved; split
      · rename_i H; exact .inr ⟨H.1,by simp [swapMove]⟩
      · exact .inl rfl
    have retained (Z : Config n h 0) (H : swapEligible i Z)
        (H' : (moved F (swapEligible i) (swapMove i) Z).triple i = .b) :
        swapMove i Z ∈ F := by
      unfold moved at H'
      split at H'
      · simp [swapMove] at H'
      · rename_i H''; exact Classical.byContradiction fun Hn => H'' ⟨H,Hn⟩
    apply Classical.byContradiction
    intro hNeg
    have H := old_only A B rfl rfl rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) hNeg (hP A hA B hB)
    rcases swap_local i (hI A hA).1 (hI B hB).1 _ _ (localForm A) (localForm B) H with H | H | H
    · apply hNeg
      refine .inr ⟨i,?_⟩
      simpa only [ca,cb, Nat.lt_succ_self,if_true] using H
    · obtain ⟨he,hc,hb⟩ := H
      have hh := old_only (swapMove i A) B rfl rfl rfl rfl
         (fun j hj => Config.setTriple_other A i j _ hj) (fun _ _ => rfl) hNeg
         (hP (swapMove i A) (retained A he hc) B hB)
      simp [swapMove,hb,RawArm,Arm.hasA,Arm.hasB,Arm.hasC] at hh
    · obtain ⟨he,hd,ha⟩ := H
      have hh := old_only A (swapMove i B) rfl rfl rfl rfl
        (fun _ _ => rfl) (fun j hj => Config.setTriple_other B i j _ hj) hNeg
        (hP A hA (swapMove i B) (retained B he hd))
      simp [swapMove,ha,RawArm,Arm.hasA,Arm.hasB,Arm.hasC] at hh

/-- Compress without changing cardinality or rank, and obtain an intersecting
family in the common paired/singleton projection. -/
theorem normalize_base {F : Family n h 0} (hg : Good F r) (hn : 2*r ≤ n+1) :
    ∃ G : Family n h 0, G.Nodup ∧ (∀ A ∈ G, A.Independent ∧ A.rank = r) ∧
      G.length = F.length ∧ (∀ A ∈ G, ∀ B ∈ G, (project A).Meets (project B)) := by
  obtain ⟨S,hs,hL,hNear,hRoot⟩ := stable_family hg
  have run (t : Nat) (ht : t ≤ n) :
      ∃ G : Family n h 0, G.Nodup ∧ (∀ A ∈ G, A.Independent ∧ A.rank = r) ∧
      G.length = F.length ∧ (∀ A ∈ G, ∀ B ∈ G, ProjPair t A B) := by
    induction t with
    | zero =>
      exact ⟨S,hs.1,hs.2.1,hL,fun A hA B hB =>
        rough_proj (stable_rough hs hn hNear hRoot A hA B hB)⟩
    | succ t ih =>
      obtain ⟨G,hN,hI,hLe,hP⟩ := ih (by omega)
      let i : Fin n := ⟨t,by omega⟩
      obtain ⟨W,hWN,hWI,hWL,hWP⟩ := advance_projection i hN hI hP
      exact ⟨W,hWN,hWI,hWL.trans hLe,hWP⟩
  obtain ⟨G,hND,hI,hL,hP⟩ := run n (Nat.le_refl n)
  exact ⟨G,hND,hI,hL,fun A hA B hB => proj_final (hP A hA B hB)⟩

end Mixed
