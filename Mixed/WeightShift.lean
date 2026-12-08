module

public import Mixed.Projected

@[expose] public section

namespace Mixed
open PairSeat
open PairSeat.Circle

namespace WeightShift

abbrev Label (n h : Nat) := Sum (Fin n × Bool) (Fin h)

def Own (P : Projected n h) : Label n h → Prop
  | .inl (j,s) => (P.paired.arm j).hasEnd s
  | .inr i => P.single i = true

theorem pairMeet_iff (P Q : Projected n h) :
    P.paired.EndpointMeets Q.paired ↔
      ∃ j s, Own P (.inl (j,s)) ∧ Own Q (.inl (j,s)) := by
  constructor
  · exact endMeet_of_endpoint
  · rintro ⟨j,s,hP,hQ⟩
    cases s
    · exact ⟨.a j,hP,hQ⟩
    · exact ⟨.leaf j,hP,hQ⟩

theorem meet_iff (P Q : Projected n h) :
    P.Meets Q ↔ ∃ x : Label n h, Own P x ∧ Own Q x := by
  constructor
  · rintro (he | ⟨i,hi,hj⟩)
    · obtain ⟨j,s,hP,hQ⟩ := (pairMeet_iff P Q).mp he
      exact ⟨.inl (j,s),hP,hQ⟩
    · exact ⟨.inr i,hi,hj⟩
  · rintro ⟨(⟨j,s⟩ | i),hP,hQ⟩
    · exact Or.inl ((pairMeet_iff P Q).mpr ⟨j,s,hP,hQ⟩)
    · exact Or.inr ⟨i,hP,hQ⟩

def insertEnd : PairSeat.Arm → Bool → PairSeat.Arm
  | .a, true | .leaf, false | .ends, _ => .ends
  | _, false => .a
  | _, true => .leaf

def put (i : Fin h) (j : Fin n) (s : Bool) (P : Projected n h) : Projected n h :=
  ⟨P.paired.update j (insertEnd (P.paired.arm j) s),
    fun l => if l=i then false else P.single l⟩

def Eligible (i : Fin h) (j : Fin n) (s : Bool) (P : Projected n h) : Prop :=
  Own P (.inr i) ∧ ¬ Own P (.inl (j,s))

@[simp] theorem put_arm (P : Projected n h) (i : Fin h) (j : Fin n) (s : Bool) :
    (put i j s P).paired.arm j = insertEnd (P.paired.arm j) s :=
  PairSeat.Config.update_at _ _ _

theorem put_arm_other (P : Projected n h) (i : Fin h) (j l : Fin n) (s : Bool) (hl : l ≠ j) :
    (put i j s P).paired.arm l = P.paired.arm l :=
  PairSeat.Config.update_other _ _ _ _ hl

@[simp] theorem put_single (P : Projected n h) (i : Fin h) (j : Fin n) (s : Bool) :
    (put i j s P).single i = false := by simp [put]

theorem put_single_other (P : Projected n h) (i l : Fin h) (j : Fin n) (s : Bool) (hl : l ≠ i) :
    (put i j s P).single l = P.single l := by simp [put,hl]

theorem put_in (P : Projected n h) (i : Fin h) (j : Fin n) (s : Bool) :
    Own (put i j s P) (.inl (j,s)) := by
  change ((put i j s P).paired.arm j).hasEnd s
  rw [put_arm]
  cases P.paired.arm j <;> cases s <;>
    simp [insertEnd,PairSeat.Arm.hasEnd,PairSeat.Arm.hasA,PairSeat.Arm.hasLeaf]

theorem put_out (P : Projected n h) (i : Fin h) (j : Fin n) (s : Bool) :
    ¬ Own (put i j s P) (.inr i) := by simp [Own]

theorem put_other (P : Projected n h) (i : Fin h) (j : Fin n) (s : Bool)
    {x : Label n h} (hi : x ≠ .inr i) (hj : x ≠ .inl (j,s)) :
    Own (put i j s P) x ↔ Own P x := by
  rcases x with (⟨l,t⟩ | l)
  · change ((put i j s P).paired.arm l).hasEnd t ↔ (P.paired.arm l).hasEnd t
    by_cases h : l=j
    · subst l
      rw [put_arm]
      cases s <;> cases t
      · exact False.elim (hj rfl)
      · cases P.paired.arm j <;> rfl
      · cases P.paired.arm j <;> rfl
      · exact False.elim (hj rfl)
    · rw [put_arm_other _ _ _ _ _ h]
  · change (put i j s P).single l = true ↔ P.single l = true
    rw [put_single_other _ _ _ _ _ (fun e => hi (congrArg Sum.inr e))]

theorem no_middle {P : Projected n h} (hP : P.Valid) (j : Fin n) : P.paired.arm j ≠ .b := by
  intro hj
  have ht : count (indices n) (fun k => k=j) ≤ Profile P.paired .middle := by
    apply total_mono
    intro k _
    by_cases hk : k=j
    · subst k; simp [indicator,hj,PairSeat.Arm.shape]
    · simp [indicator,hk]
  rw [count_once (nodup_indices n) (mem_indices j),hP.2] at ht
  omega

theorem put_valid {P : Projected n h} (hP : P.Valid) (i : Fin h) (j : Fin n) (s : Bool) :
    (put i j s P).Valid := by
  refine ⟨hP.1, count_zero ?_⟩
  intro k _ h
  change ((put i j s P).paired.arm k).shape = .middle at h
  by_cases hk : k=j
  · subst k
    rw [put_arm] at h
    cases ha : P.paired.arm j <;> cases s <;> simp [ha,insertEnd,PairSeat.Arm.shape] at h
  · rw [put_arm_other _ _ _ _ _ hk] at h
    have hn := no_middle hP k
    cases ha : P.paired.arm k <;> simp_all [PairSeat.Arm.shape]

theorem put_inj {P Q : Projected n h} {i : Fin h} {j : Fin n} {s : Bool}
    (hP : P.Valid) (hQ : Q.Valid) (eP : Eligible i j s P) (eQ : Eligible i j s Q)
    (he : put i j s P = put i j s Q) : P=Q := by
  have hp := congrArg Projected.paired he
  apply Projected.eq_of_data
  · suffices hh : P.paired.arm = Q.paired.arm by
      have hc : P.paired.centre = Q.paired.centre := hP.1.trans hQ.1.symm
      revert hh hc
      cases P.paired; cases Q.paired
      intro hh hc
      simp_all
    funext k
    have h := congrArg (fun A : PairSeat.Config n => A.arm k) hp
    by_cases hk : k=j
    · subst k
      simp only [put_arm] at h
      have hnP := no_middle hP j
      have hnQ := no_middle hQ j
      have hPa := eP.2
      have hQa := eQ.2
      change ¬ (P.paired.arm j).hasEnd s at hPa
      change ¬ (Q.paired.arm j).hasEnd s at hQa
      cases ha : P.paired.arm j <;> cases hb : Q.paired.arm j <;> cases s <;>
        simp_all [insertEnd,PairSeat.Arm.hasEnd,PairSeat.Arm.hasA,PairSeat.Arm.hasLeaf]
    · simpa only [put_arm_other _ _ _ _ _ hk] using h
  · intro l
    by_cases hl : l=i
    · subst l
      exact eP.1.trans eQ.1.symm
    · have h := congrArg (fun A : Projected n h => A.single l) he
      simpa only [put_single_other _ _ _ _ _ hl] using h


noncomputable def singles (P : Projected n h) :=
  count (indices h) (fun k => P.single k = true)

theorem put_singles {P : Projected n h} {i : Fin h} (j : Fin n) (s : Bool)
    (hi : Own P (.inr i)) : singles (put i j s P) + 1 = singles P := by
  classical
  have hh := total_replace (nodup_indices h) (mem_indices i)
    (f := fun k => indicator ((put i j s P).single k = true))
    (g := fun k => indicator (P.single k = true))
    (fun k hk => by simp only [put_single_other _ _ _ _ _ hk])
  change P.single i = true at hi
  simpa [singles,count,indicator,hi] using hh

theorem seats_total (A : PairSeat.Config n) :
    seats A = total (indices n) (fun i => (A.arm i).endSize) := by
  rw [endsize_profile]
  simp [seats, Nat.mul_comm]

theorem put_card {P : Projected n h} {i : Fin h} {j : Fin n} {s : Bool}
    (he : Eligible i j s P) : (put i j s P).card = P.card := by
  have hh := total_replace (nodup_indices n) (mem_indices j)
    (f := fun k => ((put i j s P).paired.arm k).endSize)
    (g := fun k => (P.paired.arm k).endSize)
    (fun k hk => by simp only [put_arm_other _ _ _ _ _ hk])
  have hs : ((put i j s P).paired.arm j).endSize = (P.paired.arm j).endSize+1 := by
    rw [put_arm]
    have hn := he.2
    change ¬ (P.paired.arm j).hasEnd s at hn
    cases ha : P.paired.arm j <;> cases s <;>
      simp_all [insertEnd,PairSeat.Arm.endSize,PairSeat.Arm.hasEnd,PairSeat.Arm.hasA,PairSeat.Arm.hasLeaf]
  simp only [hs, ← seats_total] at hh
  have ht := put_singles j s he.1
  change seats (put i j s P).paired + singles (put i j s P) = seats P.paired + singles P
  omega

theorem put_doubles (P : Projected n h) (i : Fin h) (j : Fin n) (s : Bool) :
    P.doubles ≤ (put i j s P).doubles := by
  classical
  apply total_mono
  intro k _
  by_cases hk : k=j
  · subst k
    change indicator ((P.paired.arm j).shape = .double) ≤
      indicator (((put i j s P).paired.arm j).shape = .double)
    rw [put_arm]
    cases ha : P.paired.arm j <;> cases s <;>
      simp [ha,insertEnd,PairSeat.Arm.shape,indicator]
  · change indicator ((P.paired.arm k).shape = .double) ≤
      indicator (((put i j s P).paired.arm k).shape = .double)
    rw [put_arm_other _ _ _ _ _ hk]
    exact Nat.le_refl _

def FamilyOK (r : Nat) (X : List (Projected n h)) : Prop :=
  X.Nodup ∧ (∀ P ∈ X, P.Valid ∧ P.card ≤ r) ∧ (∀ P ∈ X, ∀ Q ∈ X, P.Meets Q)

def Closed (X : List (Projected n h)) : Prop :=
  ∀ i j s P, P ∈ X → Eligible i j s P → put i j s P ∈ X

def Moves (X : List (Projected n h)) (i : Fin h) (j : Fin n) (s : Bool) (P : Projected n h) :=
  Eligible i j s P ∧ put i j s P ∉ X

noncomputable def shift (X : List (Projected n h)) (i : Fin h) (j : Fin n) (s : Bool)
    (P : Projected n h) : Projected n h := by
  classical exact if Moves X i j s P then put i j s P else P

@[simp] theorem shift_yes {X : List (Projected n h)} {i j s P} (hm : Moves X i j s P) :
    shift X i j s P = put i j s P := by
  unfold shift
  split
  · rfl
  · contradiction

@[simp] theorem shift_no {X : List (Projected n h)} {i j s P} (hm : ¬ Moves X i j s P) :
    shift X i j s P = P := by
  unfold shift
  split
  · contradiction
  · rfl

theorem moved_still_meets {X : List (Projected n h)} {i j s P Q}
    (hX : ∀ A ∈ X, ∀ B ∈ X, A.Meets B) (hP : P ∈ X) (hQ : Q ∈ X)
    (hm : Moves X i j s P) (hs : ¬ Moves X i j s Q) :
    (put i j s P).Meets Q := by
  classical
  apply (meet_iff _ _).mpr
  obtain ⟨x,hxP,hxQ⟩ := (meet_iff _ _).mp (hX P hP Q hQ)
  have hn : x ≠ .inl (j,s) := fun he => hm.1.2 (he ▸ hxP)
  by_cases hi : x = .inr i
  · subst x
    by_cases hj : Own Q (.inl (j,s))
    · exact ⟨.inl (j,s),put_in _ _ _ _,hj⟩
    · have hq : put i j s Q ∈ X := Classical.byContradiction (fun hh => hs ⟨⟨hxQ,hj⟩,hh⟩)
      obtain ⟨y,hyP,hyQ⟩ := (meet_iff _ _).mp (hX P hP _ hq)
      have hi' : y ≠ .inr i := fun he => put_out Q i j s (he ▸ hyQ)
      have hj' : y ≠ .inl (j,s) := fun he => hm.1.2 (he ▸ hyP)
      exact ⟨y,(put_other P i j s hi' hj').mpr hyP,(put_other Q i j s hi' hj').mp hyQ⟩
  · exact ⟨x,(put_other P i j s hi hn).mpr hxP,hxQ⟩

theorem meets_symm {P Q : Projected n h} (h : P.Meets Q) : Q.Meets P := by
  obtain ⟨x,hx,hy⟩ := (meet_iff _ _).mp h
  exact (meet_iff _ _).mpr ⟨x,hy,hx⟩

theorem shift_family {r : Nat} {X : List (Projected n h)} (hX : FamilyOK r X)
    (i : Fin h) (j : Fin n) (s : Bool) : FamilyOK r (X.map (shift X i j s)) := by
  classical
  refine ⟨nodup_map_on _ hX.1 ?_, ?_, ?_⟩
  · intro P hP Q hQ he
    by_cases hp : Moves X i j s P <;> by_cases hq : Moves X i j s Q
    · rw [shift_yes hp,shift_yes hq] at he
      exact put_inj (hX.2.1 P hP).1 (hX.2.1 Q hQ).1 hp.1 hq.1 he
    · rw [shift_yes hp,shift_no hq] at he
      exact False.elim (hp.2 (he.symm ▸ hQ))
    · rw [shift_no hp,shift_yes hq] at he
      exact False.elim (hq.2 (he ▸ hP))
    · simpa only [shift_no hp,shift_no hq] using he
  · intro R hR
    obtain ⟨P,hP,rfl⟩ := List.mem_map.mp hR
    obtain ⟨hv,hc⟩ := hX.2.1 P hP
    by_cases hp : Moves X i j s P
    · rw [shift_yes hp]
      exact ⟨put_valid hv i j s, (put_card hp.1).symm ▸ hc⟩
    · simpa only [shift_no hp] using And.intro hv hc
  · intro A hA B hB
    obtain ⟨P,hP,rfl⟩ := List.mem_map.mp hA
    obtain ⟨Q,hQ,rfl⟩ := List.mem_map.mp hB
    by_cases hp : Moves X i j s P <;> by_cases hq : Moves X i j s Q
    · rw [shift_yes hp,shift_yes hq]
      exact (meet_iff _ _).mpr ⟨.inl (j,s),put_in _ _ _ _,put_in _ _ _ _⟩
    · rw [shift_yes hp,shift_no hq]
      exact moved_still_meets hX.2.2 hP hQ hp hq
    · rw [shift_no hp,shift_yes hq]
      exact meets_symm (moved_still_meets hX.2.2 hQ hP hq hp)
    · rw [shift_no hp,shift_no hq]
      exact hX.2.2 P hP Q hQ

theorem normalize_weighted (w : Projected n h → Nat)
    (hw : ∀ P Q, P.Valid → Q.Valid → P.card=Q.card → P.doubles ≤ Q.doubles → w P ≤ w Q)
    {r : Nat} {X : List (Projected n h)} (hX : FamilyOK r X) :
    ∃ K, FamilyOK r K ∧ Closed K ∧ total X w ≤ total K w := by
  classical
  suffices hh : ∀ m (Y : List (Projected n h)), total Y singles = m → FamilyOK r Y →
      ∃ K, FamilyOK r K ∧ Closed K ∧ total Y w ≤ total K w by
    exact hh _ _ rfl hX
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro Y hm hY
    by_cases hc : Closed Y
    · exact ⟨Y,hY,hc,Nat.le_refl _⟩
    · have hex : ∃ i j s P, P ∈ Y ∧ Moves Y i j s P := by
        apply Classical.byContradiction
        intro hno
        apply hc
        intro i j s P hP he
        exact Classical.byContradiction (fun hh => hno ⟨i,j,s,P,hP,he,hh⟩)
      obtain ⟨i,j,s,P,hP,he,hn⟩ := hex
      let Z := Y.map (shift Y i j s)
      have hZ : FamilyOK r Z := shift_family hY i j s
      have hlt : total Z singles < m := by
        rw [← hm]
        unfold Z
        rw [total_map]
        apply total_lt
        · intro Q _
          by_cases hq : Moves Y i j s Q
          · rw [shift_yes hq]
            have := put_singles j s hq.1.1
            omega
          · exact (shift_no hq).symm ▸ Nat.le_refl _
        · refine ⟨P,hP,?_⟩
          rw [shift_yes (show Moves Y i j s P from ⟨he,hn⟩)]
          have := put_singles j s he.1
          omega
      obtain ⟨K,hK,hKc,hZw⟩ := ih _ hlt Z rfl hZ
      refine ⟨K,hK,hKc,Nat.le_trans ?_ hZw⟩
      unfold Z
      rw [total_map]
      apply total_mono
      intro Q hQ
      by_cases hq : Moves Y i j s Q
      · rw [shift_yes hq]
        have hv := (hY.2.1 Q hQ).1
        exact hw _ _ hv (put_valid hv i j s) (put_card hq.1).symm (put_doubles Q i j s)
      · exact (shift_no hq).symm ▸ Nat.le_refl _


theorem left_has_single {P : Projected n h} {i : Fin h} (hi : Own P (.inr i)) : 1 ≤ singles P := by
  have hh : count (indices h) (fun k => k=i) ≤ singles P := by
    apply total_mono
    intro k _
    classical
    change P.single i = true at hi
    by_cases hk : k=i
    · subst k; simp [indicator,hi]
    · simp [indicator,hk]
  rwa [count_once (nodup_indices h) (mem_indices i)] at hh

theorem spare_endpoint {P Q : Projected n h} {r : Nat} {i : Fin h}
    (hn : 2*r ≤ n+1) (hp : P.card ≤ r) (hq : Q.card ≤ r)
    (hi : Own P (.inr i)) (hj : Own Q (.inr i)) :
    ∃ j s, ¬ Own P (.inl (j,s)) ∧ ¬ Own Q (.inl (j,s)) := by
  classical
  apply Classical.byContradiction
  intro hc
  have hcnt : total (pairIndices n) (fun _ => 1) ≤
      count (pairIndices n) (fun k => (P.paired.arm k.1).hasEnd k.2) +
      count (pairIndices n) (fun k => (Q.paired.arm k.1).hasEnd k.2) := by
    unfold count
    rw [← total_add]
    apply total_mono
    rintro ⟨j,s⟩ _
    have ht : Own P (.inl (j,s)) ∨ Own Q (.inl (j,s)) :=
      Classical.byContradiction (fun hh => hc ⟨j,s,(fun a => hh (Or.inl a)),fun a => hh (Or.inr a)⟩)
    rcases ht with hp' | hq'
    · change (P.paired.arm j).hasEnd s at hp'
      simp [indicator,hp']
    · change (Q.paired.arm j).hasEnd s at hq'
      simp [indicator,hq']
  rw [total_one,length_pairIndices,count_endpoint_incidence,count_endpoint_incidence] at hcnt
  change seats P.paired + singles P ≤ r at hp
  change seats Q.paired + singles Q ≤ r at hq
  have hi' := left_has_single hi
  have hj' := left_has_single hj
  unfold seats at hp hq
  omega

theorem closed_pairs_intersect {X : List (Projected n h)} {r : Nat} (hX : FamilyOK r X)
    (hc : Closed X) (hn : 2*r ≤ n+1) {P Q : Projected n h} (hP : P ∈ X) (hQ : Q ∈ X) :
    P.paired.EndpointMeets Q.paired := by
  classical
  apply Classical.byContradiction
  intro hnone
  have erase : ∀ L : List (Fin h), ∃ R ∈ X, ¬ R.paired.EndpointMeets Q.paired ∧
      ∀ i ∈ L, ¬ (Own R (.inr i) ∧ Own Q (.inr i)) := by
    intro L
    induction L with
    | nil => exact ⟨P,hP,hnone,by simp⟩
    | cons i L ih =>
      obtain ⟨R,hR,hd,hs⟩ := ih
      by_cases hi : Own R (.inr i) ∧ Own Q (.inr i)
      · obtain ⟨j,s,hj,hjQ⟩ := spare_endpoint hn (hX.2.1 R hR).2 (hX.2.1 Q hQ).2 hi.1 hi.2
        refine ⟨put i j s R,hc _ _ _ _ hR ⟨hi.1,hj⟩, ?_, ?_⟩
        · intro hh
          obtain ⟨l,t,hL,hQ'⟩ := (pairMeet_iff _ _).mp hh
          have he : (Sum.inl (l,t) : Label n h) ≠ .inl (j,s) := fun eq => hjQ (eq ▸ hQ')
          apply hd
          exact (pairMeet_iff _ _).mpr ⟨l,t,(put_other R i j s (by simp) he).mp hL,hQ'⟩
        · intro k hk hh
          rcases List.mem_cons.mp hk with (rfl | hk)
          · exact put_out R k j s hh.1
          · by_cases he : k=i
            · subst k
              exact put_out R i j s hh.1
            · exact hs k hk ⟨(put_other R i j s
                  (fun e => he (Sum.inr.inj e)) (by simp)).mp hh.1, hh.2⟩
      · refine ⟨R,hR,hd,?_⟩
        intro k hk
        rcases List.mem_cons.mp hk with (rfl | hk)
        · exact hi
        · exact hs k hk
  obtain ⟨R,hR,hd,hs⟩ := erase (indices h)
  rcases hX.2.2 R hR Q hQ with (hh | ⟨i,hi,hj⟩)
  · exact hd hh
  · exact hs i (mem_indices i) ⟨hi,hj⟩

end WeightShift
end Mixed
