module

public import Mixed.WeightShift
public import Mixed.Completion

@[expose] public section

namespace Mixed
open PairSeat
open WeightShift

private theorem all_fibres {O : List β} (hn : O.Nodup) {G : List α} (f : α → β)
    (hf : ∀ a ∈ G, f a ∈ O) :
    G.length = total O (fun b => count G (fun a => f a = b)) := by
  have hh := count_split_fibres hn f hf (fun _ => True)
  have he : select O (fun _ => True) = O := by classical simp [select]
  rw [he] at hh
  simpa [count,indicator,total_one] using hh

private theorem total_group (xs : List α) (keys : Listing β) (tag : α → β) (f : α → Nat) :
    total xs f =
      total keys.items (fun k => total (select xs (fun x => tag x=k)) f) := by
  simp only [total_select]
  rw [total_comm]
  apply total_congr_on
  intro x _
  rw [total_scale]
  change f x = count keys.items (fun k => tag x=k) * f x
  have he : count keys.items (fun k => tag x=k) = count keys.items (fun k => k=tag x) :=
    count_congr (fun _ _ => eq_comm)
  rw [he,count_once keys.nodup (keys.full (tag x)),Nat.one_mul]

noncomputable def marginal (r h : Nat) (Q : PairSeat.Config n) : Nat :=
  total (Listing.bool.functions h).items (fun s => weight r (⟨Q,s⟩ : Projected n h))

theorem pure_of_layer {P Q : PairSeat.Config n} (hp : Pure P) (h : layer Q = layer P) : Pure Q :=
  ⟨(layer_data h).1.trans hp.1, ((layer_data h).2 .middle).trans hp.2⟩

theorem marginal_layer (r h : Nat) {P Q : PairSeat.Config n} (hp : Pure P)
    (he : layer Q=layer P) : marginal r h Q = marginal r h P := by
  unfold marginal
  apply total_congr_on
  intro s _
  have hn := pure_of_layer hp he
  have hd := (layer_data he).2
  exact weight_congr hn hp
    (by change seats Q + _ = seats P + _; simp only [seats,hd .double,hd .single])
    (hd .double)

theorem sum_projected_by_pair (r n h : Nat) (p : PairSeat.Config n → Prop) :
    total (select (Projected.listing n h).items (fun P => p P.paired)) (weight r) =
      total (select (PairSeat.Config.listing n).items p) (marginal r h) := by
  rw [total_select,total_select]
  change total ((CountingPair (PairSeat.Config.listing n).items (Listing.bool.functions h).items).map
    (fun p => (⟨p.1,p.2⟩ : Projected n h)))
    (fun P => indicator (p P.paired) * weight r P) = _
  rw [total_map,total_countingPair]
  apply total_congr_on
  intro Q _
  classical
  by_cases hp : p Q
  · simp [indicator,hp,marginal]
  · simp [indicator,hp,total_const]

private theorem expansive_total (E : Listing α) {X : List α} {p : α → Prop}
    (hd : X.Nodup) (hp : ∀ x∈X, p x) (w : α → Nat) :
    total X w ≤ total (select E.items p) w := by
  have he := perm_of_mem_iff hd (nodup_select E.nodup (fun x => x∈X)) (fun x => by
    rw [mem_select]; exact ⟨fun h => ⟨E.full x,h⟩,And.right⟩)
  rw [total_perm he, total_select,total_select]
  apply total_mono
  intro x _
  classical
  by_cases hx : x∈X
  · simp [indicator,hx,hp x hx]
  · simp [indicator,hx]

theorem weighted_pair_bound {K : List (PairSeat.Config n)} {r h : Nat}
    (hv : ∀ P∈K, Pure P ∧ seats P ≤ r) (hn : 2*r ≤ n+1)
    (hm : ∀ P∈K, ∀ Q∈K, P.EndpointMeets Q) (j : Fin n) :
    total (select (PairSeat.Config.listing n).items (fun P => P∈K)) (marginal r h) ≤
      total (select (PairSeat.Config.listing n).items (fun P => P.Has (.leaf j))) (marginal r h) := by
  classical
  rw [total_group _ (layerListing n) layer, total_group _ (layerListing n) layer]
  apply total_mono
  intro k _
  let X := select (select (PairSeat.Config.listing n).items (fun P => P∈K)) (fun P => layer P=k)
  let Y := select (select (PairSeat.Config.listing n).items (fun P => P.Has (.leaf j))) (fun P => layer P=k)
  change total X (marginal r h) ≤ total Y (marginal r h)
  cases he : X with
  | nil => simp
  | cons P L =>
    have hP : P∈X := he.symm ▸ List.Mem.head _
    have hPK : P∈K := (mem_select.mp (mem_select.mp hP).1).2
    have hPL : layer P=k := (mem_select.mp hP).2
    obtain ⟨hPu,hPs⟩ := hv P hPK
    have hPX : X.Perm (select (orbit P) (fun Q => Q∈K)) := by
      apply perm_of_mem_iff (nodup_select (nodup_select (PairSeat.Config.listing n).nodup _) _)
        (nodup_select (orbit_nodup P) _)
      intro Q
      simp only [X, mem_select, orbit_mem]
      exact ⟨fun ⟨⟨_,hk⟩,hl⟩ => ⟨⟨pure_independent (hv Q hk).1,hl.trans hPL.symm⟩,hk⟩,
        fun ⟨⟨_,hl⟩,hk⟩ => ⟨⟨(PairSeat.Config.listing n).full Q,hk⟩,hl.trans hPL⟩⟩
    have hPY : Y.Perm (select (orbit P) (fun Q => Q.Has (.leaf j))) := by
      apply perm_of_mem_iff (nodup_select (nodup_select (PairSeat.Config.listing n).nodup _) _)
        (nodup_select (orbit_nodup P) _)
      intro Q
      simp only [Y, mem_select, orbit_mem]
      exact ⟨fun ⟨⟨_,hk⟩,hl⟩ =>
        ⟨⟨pure_independent (pure_of_layer hPu (hl.trans hPL.symm)),hl.trans hPL.symm⟩,hk⟩,
        fun ⟨⟨_,hl⟩,hk⟩ => ⟨⟨(PairSeat.Config.listing n).full Q,hk⟩,hl.trans hPL⟩⟩
    have hXW : total X (marginal r h) = X.length * marginal r h P := by
      rw [← total_const]
      exact total_congr_on (fun Q hQ => marginal_layer r h hPu ((mem_select.mp hQ).2.trans hPL.symm))
    have hYW : total Y (marginal r h) = Y.length * marginal r h P := by
      rw [← total_const]
      exact total_congr_on (fun Q hQ => marginal_layer r h hPu ((mem_select.mp hQ).2.trans hPL.symm))
    rw [← he,hXW,hYW,hPX.length_eq,hPY.length_eq,← count_length,← count_length]
    exact Nat.mul_le_mul_right _ (pure_paired_bound hPK hPu (by omega) hm j)


theorem projected_star_mass (r h : Nat) (j : Fin n) :
    (star (q := 0) (h := h) r (.t3 j)).length =
      total (select (PairSeat.Config.listing n).items (fun Q => Q.Has (.leaf j))) (marginal r h) := by
  let G := rankSets n h 0 r
  have hh := count_split_fibres (Projected.listing n h).nodup
    (G := G) project (fun A _ => (Projected.listing n h).full (project A))
    (fun P => P.paired.Has (.leaf j))
  have he : count G (fun A => (project A).paired.Has (.leaf j)) =
      (star (q := 0) (h := h) r (.t3 j)).length := by
    change _ = (select G (fun A => A.Has (.t3 j))).length
    rw [← count_length G (fun A => A.Has (.t3 j))]
    exact count_congr (fun A _ => project_leaf_iff A j)
  rw [← sum_projected_by_pair, ← he,hh]
  apply total_congr_on
  intro P _
  rw [count_length]
  apply List.Perm.length_eq
  apply perm_of_mem_iff
    (nodup_select (nodup_select (Config.listing n h 0).nodup _) _) (complete_nodup r P)
  intro A
  rw [mem_select]
  change (A ∈ rankSets n h 0 r ∧ project A=P) ↔ A ∈ complete r P
  rw [rankSets_mem,complete_mem,and_assoc]

theorem bound_base {F : Family n h 0} (hF : F.Nodup)
    (hind : ∀ A∈F, A.Independent ∧ A.rank=r) (hn : 2*r ≤ n+1)
    (hint : ∀ A∈F, ∀ B∈F, (project A).Meets (project B)) (j : Fin n) :
    F.length ≤ (star r (.t3 j) : Family n h 0).length := by
  classical
  let E := Projected.listing n h
  let X := select E.items (fun P => P ∈ F.map project)
  have source : ∀ P∈X, ∃ A∈F, project A=P := by
    intro P hP
    exact List.mem_map.mp (mem_select.mp hP).2
  have hX : FamilyOK r X := by
    refine ⟨nodup_select E.nodup _,?_,?_⟩
    · intro P hp
      obtain ⟨A,hA,rfl⟩ := source P hp
      exact ⟨project_valid A,(hind A hA).2 ▸ project_card_le A⟩
    · intro P hp Q hq
      obtain ⟨A,hA,rfl⟩ := source P hp
      obtain ⟨B,hB,rfl⟩ := source Q hq
      exact hint A hA B hB
  have hm : F.length ≤ total X (weight r) := by
    rw [all_fibres E.nodup project (fun A _ => E.full (project A))]
    have he : total E.items (fun P => count F (fun A => project A=P)) =
        total X (fun P => count F (fun A => project A=P)) := by
      unfold X
      rw [total_select]
      apply total_congr_on
      intro P _
      by_cases hp : P∈F.map project
      · simp [indicator,hp]
      · have hz : count F (fun A => project A=P) = 0 := count_zero
          (fun A hA hAP => hp (List.mem_map.mpr ⟨A,hA,hAP⟩))
        simp [indicator,hp,hz]
    rw [he]
    apply total_mono
    intro P _
    rw [count_length]
    apply length_le_of_subset (nodup_select hF _)
    intro A hA
    obtain ⟨ha,hp⟩ := mem_select.mp hA
    obtain ⟨hi,hr⟩ := hind A ha
    exact complete_mem.mpr ⟨hi,hr,hp⟩
  obtain ⟨Z,hZ,hclosed,hw⟩ := normalize_weighted (weight r)
    (fun P Q hp hq he hd => weight_mono hp hq he hd) hX
  let K := Z.map Projected.paired
  have hv : ∀ P∈K, Pure P ∧ seats P ≤ r := by
    intro P hP
    obtain ⟨Q,hQ,rfl⟩ := List.mem_map.mp hP
    have hc := (hZ.2.1 Q hQ).2
    exact ⟨(hZ.2.1 Q hQ).1,Nat.le_trans (Nat.le_add_right _ _) hc⟩
  have hmeet : ∀ P∈K, ∀ Q∈K, P.EndpointMeets Q := by
    intro P hp Q hq
    obtain ⟨A,hA,rfl⟩ := List.mem_map.mp hp
    obtain ⟨B,hB,rfl⟩ := List.mem_map.mp hq
    exact closed_pairs_intersect hZ hclosed hn hA hB
  have hz : total Z (weight r) ≤
      total (select (PairSeat.Config.listing n).items (fun P => P∈K)) (marginal r h) := by
    rw [← sum_projected_by_pair]
    exact expansive_total E hZ.1 (fun P hP => List.mem_map.mpr ⟨P,hP,rfl⟩) (weight r)
  calc
    _ ≤ total X (weight r) := hm
    _ ≤ total Z (weight r) := hw
    _ ≤ total (select (PairSeat.Config.listing n).items (fun P => P∈K)) (marginal r h) := hz
    _ ≤ total (select (PairSeat.Config.listing n).items (fun Q => Q.Has (.leaf j))) (marginal r h) :=
      weighted_pair_bound hv hn hmeet j
    _ = _ := (projected_star_mass r h j).symm

/-- The complete short-label marginal, grouped by the number of short labels. -/
theorem marginal_exact (r h : Nat) (Q : PairSeat.Config n) (hQ : Pure Q) :
    marginal r h Q = total (indices (h+1)) (fun b =>
      binom h (b.val : Int) *
        (binom (n+h+Profile Q .double-(seats Q+b.val))
            ((r : Int)-((seats Q+b.val : Nat) : Int)) +
          indicator (seats Q+b.val+1=r ∧ Profile Q .double=0))) := by
  let size := fun s : Fin h → Bool => count (indices h) (fun i => s i=true)
  have size_le (s : Fin h → Bool) : size s ≤ h := by
    change count (indices h) (fun i => s i=true) ≤ h
    rw [count_length]
    exact Nat.le_trans (by classical exact List.filter_sublist.length_le)
      (Nat.le_of_eq (length_indices h))
  let tag := fun s : Fin h → Bool => (⟨size s,Nat.lt_succ_of_le (size_le s)⟩ : Fin (h+1))
  let C := fun b : Fin (h+1) =>
    binom (n+h+Profile Q .double-(seats Q+b.val)) ((r : Int)-((seats Q+b.val : Nat) : Int)) +
      indicator (seats Q+b.val+1=r ∧ Profile Q .double=0)
  unfold marginal
  rw [total_group _ (Listing.fin (h+1)) tag]
  change total (indices (h+1)) _ = total (indices (h+1)) (fun b => binom h (b.val : Int) * C b)
  apply total_congr_on
  intro b _
  let Y := select (Listing.bool.functions h).items (fun s => tag s=b)
  change total Y _ = _
  have he : total Y (fun s => weight r (⟨Q,s⟩ : Projected n h)) = total Y (fun _ => C b) := by
    apply total_congr_on
    intro s hs
    have hz : size s = b.val := congrArg Fin.val (mem_select.mp hs).2
    rw [weight_exact r (⟨Q,s⟩ : Projected n h) (show (⟨Q,s⟩ : Projected n h).Valid from hQ)]
    change binom (n+h+Profile Q .double-(seats Q+size s))
      ((r : Int)-((seats Q+size s : Nat) : Int)) +
      indicator (seats Q+size s+1=r ∧ Profile Q .double=0) = C b
    rw [hz]
  rw [he,total_const]
  have hcount : Y.length = binom h (b.val : Int) := by
    unfold Y
    rw [← count_length]
    calc
      _ = count (Listing.bool.functions h).items (fun s => size s=b.val) :=
        count_congr (fun s _ => ⟨congrArg Fin.val,fun hs => Fin.ext (show (tag s).val = b.val from hs)⟩)
      _ = _ := single_layer_count h b.val
  rw [hcount]

end Mixed
