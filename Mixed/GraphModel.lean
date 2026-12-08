import Mixed.Model

namespace Mixed
open PairSeat (Listing CountingPair mem_countingPair nodup_countingPair indices
  mem_indices nodup_indices length_indices total total_const total_one total_mono
  count indicator nodup_map_on total_map total_countingPair total_add total_append total_cons
  total_congr_on count_congr)

private inductive Pos2 where
  | one | two
  deriving DecidableEq

private def Pos2.listing : Listing Pos2 where
  items := [.one, .two]
  nodup := by decide
  full := by intro i; cases i <;> decide

private def v2 (p : Fin h × Pos2) : Vertex n h q :=
  match p.2 with
  | .one => .s1 p.1
  | .two => .s2 p.1

private def vs2 (n h q : Nat) : List (Vertex n h q) :=
  (CountingPair (indices h) Pos2.listing.items).map v2

private theorem vs2_nodup (n h q : Nat) : (vs2 n h q).Nodup := by
  apply nodup_map_on _ (nodup_countingPair (nodup_indices h) Pos2.listing.nodup)
  intro ⟨i,p⟩ _ ⟨j,s⟩ _ he
  cases p <;> cases s <;> cases he <;> rfl

private inductive Pos3 where
  | one | two | three
  deriving DecidableEq

private def Pos3.listing : Listing Pos3 where
  items := [.one, .two, .three]
  nodup := by decide
  full := by intro i; cases i <;> decide

private def v3 (p : Fin n × Pos3) : Vertex n h q :=
  match p.2 with
  | .one => .t1 p.1
  | .two => .t2 p.1
  | .three => .t3 p.1

private def vs3 (n h q : Nat) : List (Vertex n h q) :=
  (CountingPair (indices n) Pos3.listing.items).map v3

private theorem vs3_nodup (n h q : Nat) : (vs3 n h q).Nodup := by
  apply nodup_map_on _ (nodup_countingPair (nodup_indices n) Pos3.listing.nodup)
  intro ⟨i,p⟩ _ ⟨j,s⟩ _ he
  cases p <;> cases s <;> cases he <;> rfl

private inductive Pos4 where
  | one | two | three | four
  deriving DecidableEq

private def Pos4.listing : Listing Pos4 where
  items := [.one, .two, .three, .four]
  nodup := by decide
  full := by intro i; cases i <;> decide

private def v4 (p : Fin q × Pos4) : Vertex n h q :=
  match p.2 with
  | .one => .q1 p.1
  | .two => .q2 p.1
  | .three => .q3 p.1
  | .four => .q4 p.1

private def vs4 (n h q : Nat) : List (Vertex n h q) :=
  (CountingPair (indices q) Pos4.listing.items).map v4

private theorem vs4_nodup (n h q : Nat) : (vs4 n h q).Nodup := by
  apply nodup_map_on _ (nodup_countingPair (nodup_indices q) Pos4.listing.nodup)
  intro ⟨i,p⟩ _ ⟨j,s⟩ _ he
  cases p <;> cases s <;> cases he <;> rfl

def vertices (n h q : Nat) : List (Vertex n h q) :=
  .centre :: (vs2 n h q ++ (vs3 n h q ++ vs4 n h q))

theorem vertex_mem (v : Vertex n h q) : v ∈ vertices n h q := by
  cases v with
  | centre => exact .head _
  | s1 i => exact .tail _ (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨(i,.one),mem_countingPair.mpr ⟨mem_indices i,Pos2.listing.full _⟩,rfl⟩)))
  | s2 i => exact .tail _ (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨(i,.two),mem_countingPair.mpr ⟨mem_indices i,Pos2.listing.full _⟩,rfl⟩)))
  | t1 i => exact .tail _ (List.mem_append.mpr (.inr (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨(i,.one),mem_countingPair.mpr ⟨mem_indices i,Pos3.listing.full _⟩,rfl⟩)))))
  | t2 i => exact .tail _ (List.mem_append.mpr (.inr (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨(i,.two),mem_countingPair.mpr ⟨mem_indices i,Pos3.listing.full _⟩,rfl⟩)))))
  | t3 i => exact .tail _ (List.mem_append.mpr (.inr (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨(i,.three),mem_countingPair.mpr ⟨mem_indices i,Pos3.listing.full _⟩,rfl⟩)))))
  | q1 i => exact .tail _ (List.mem_append.mpr (.inr (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨(i,.one),mem_countingPair.mpr ⟨mem_indices i,Pos4.listing.full _⟩,rfl⟩)))))
  | q2 i => exact .tail _ (List.mem_append.mpr (.inr (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨(i,.two),mem_countingPair.mpr ⟨mem_indices i,Pos4.listing.full _⟩,rfl⟩)))))
  | q3 i => exact .tail _ (List.mem_append.mpr (.inr (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨(i,.three),mem_countingPair.mpr ⟨mem_indices i,Pos4.listing.full _⟩,rfl⟩)))))
  | q4 i => exact .tail _ (List.mem_append.mpr (.inr (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨(i,.four),mem_countingPair.mpr ⟨mem_indices i,Pos4.listing.full _⟩,rfl⟩)))))

theorem vertices_nodup (n h q : Nat) : (vertices n h q).Nodup := by
  rw [vertices, List.nodup_cons]
  refine ⟨?_, ?_⟩
  · intro hm
    simp only [List.mem_append, vs2, vs3, vs4, List.mem_map] at hm
    rcases hm with ⟨⟨_,i⟩,_,he⟩ | ⟨⟨_,i⟩,_,he⟩ | ⟨⟨_,i⟩,_,he⟩
    all_goals cases i <;> cases he
  · apply List.pairwise_append.mpr
    refine ⟨vs2_nodup _ _ _,?_,?_⟩
    · apply List.pairwise_append.mpr
      refine ⟨vs3_nodup _ _ _,vs4_nodup _ _ _,?_⟩
      intro x hx y hy he
      obtain ⟨⟨_,i⟩,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨⟨_,j⟩,_,rfl⟩ := List.mem_map.mp hy
      cases i <;> cases j <;> cases he
    · intro x hx y hy he
      obtain ⟨⟨_,i⟩,_,rfl⟩ := List.mem_map.mp hx
      rcases List.mem_append.mp hy with hy | hy
      · obtain ⟨⟨_,j⟩,_,rfl⟩ := List.mem_map.mp hy
        cases i <;> cases j <;> cases he
      · obtain ⟨⟨_,j⟩,_,rfl⟩ := List.mem_map.mp hy
        cases i <;> cases j <;> cases he

def VertexSet (n h q : Nat) := Vertex n h q → Prop

def IndependentSet (S : VertexSet n h q) : Prop := ∀ u v, S u → S v → ¬ Edge u v

noncomputable def vertexCard (S : VertexSet n h q) : Nat := count (vertices n h q) S

theorem independent_has (A : Config n h q) (hi : A.Independent) : IndependentSet A.Has := by
  intro u v hu hv he
  cases u <;> cases v <;> simp only [Edge] at he
  · exact (hi.2.2 hu).1 _ hv
  · exact (hi.2.2 hu).2.1 _ hv
  · exact (hi.2.2 hu).2.2 _ hv
  · exact (hi.2.2 hv).1 _ hu
  · subst_vars
    rename_i i
    simp only [Config.Has] at hu hv
    cases he : A.short i <;> simp_all [Arm.hasA,Arm.hasB,Arm.hasC,Arm.hasLeaf]
  · subst_vars
    rename_i i
    simp only [Config.Has] at hu hv
    cases he : A.short i <;> simp_all [Arm.hasA,Arm.hasB,Arm.hasC,Arm.hasLeaf]
  · exact (hi.2.2 hv).2.1 _ hu
  · subst_vars
    rename_i i
    simp only [Config.Has] at hu hv
    cases he : A.triple i <;> simp_all [Arm.hasA,Arm.hasB,Arm.hasC,Arm.hasLeaf]
  · subst_vars
    rename_i i
    simp only [Config.Has] at hu hv
    cases he : A.triple i <;> simp_all [Arm.hasA,Arm.hasB,Arm.hasC,Arm.hasLeaf]
  · subst_vars
    rename_i i
    simp only [Config.Has] at hu hv
    cases he : A.triple i <;> simp_all [Arm.hasA,Arm.hasB,Arm.hasC,Arm.hasLeaf]
  · subst_vars
    rename_i i
    simp only [Config.Has] at hu hv
    cases he : A.triple i <;> simp_all [Arm.hasA,Arm.hasB,Arm.hasC,Arm.hasLeaf]
  · exact (hi.2.2 hv).2.2 _ hu
  · subst_vars
    rename_i i
    simp only [Config.Has] at hu hv
    cases he : A.quad i <;> simp_all [Arm.hasA,Arm.hasB,Arm.hasC,Arm.hasLeaf]
  · subst_vars
    rename_i i
    simp only [Config.Has] at hu hv
    cases he : A.quad i <;> simp_all [Arm.hasA,Arm.hasB,Arm.hasC,Arm.hasLeaf]
  · subst_vars
    rename_i i
    simp only [Config.Has] at hu hv
    cases he : A.quad i <;> simp_all [Arm.hasA,Arm.hasB,Arm.hasC,Arm.hasLeaf]
  · subst_vars
    rename_i i
    simp only [Config.Has] at hu hv
    cases he : A.quad i <;> simp_all [Arm.hasA,Arm.hasB,Arm.hasC,Arm.hasLeaf]
  · subst_vars
    rename_i i
    simp only [Config.Has] at hu hv
    cases he : A.quad i <;> simp_all [Arm.hasA,Arm.hasB,Arm.hasC,Arm.hasLeaf]
  · subst_vars
    rename_i i
    simp only [Config.Has] at hu hv
    cases he : A.quad i <;> simp_all [Arm.hasA,Arm.hasB,Arm.hasC,Arm.hasLeaf]

theorem rank_vertexCard (A : Config n h q) (hi : A.Independent) :
    vertexCard A.Has = A.rank := by
  have hc : indicator (A.Has .centre) = A.centre.toNat := by
    classical
    cases hcentre : A.centre <;> simp [Config.Has,hcentre,Bool.toNat,indicator]
  have h2 : total (vs2 n h q) (fun v => indicator (A.Has v)) =
      total (indices h) (fun i => (A.short i).size) := by
    rw [vs2, total_map, total_countingPair]
    apply total_congr_on
    intro i _
    classical
    have hv := hi.1 i
    cases he : A.short i <;> simp_all [Pos2.listing,v2,Config.Has,Arm.hasA,Arm.hasB,Arm.hasC,Arm.hasLeaf,Arm.size,indicator]
  have h3 : total (vs3 n h q) (fun v => indicator (A.Has v)) =
      total (indices n) (fun i => (A.triple i).size) := by
    rw [vs3, total_map, total_countingPair]
    apply total_congr_on
    intro i _
    classical
    have hv := hi.2.1 i
    cases he : A.triple i <;> simp_all [Pos3.listing,v3,Config.Has,Arm.hasA,Arm.hasB,Arm.hasC,Arm.hasLeaf,Arm.size,indicator]
  have h4 : total (vs4 n h q) (fun v => indicator (A.Has v)) =
      total (indices q) (fun i => (A.quad i).size) := by
    rw [vs4, total_map, total_countingPair]
    apply total_congr_on
    intro i _
    classical
    cases he : A.quad i <;> simp_all [Pos4.listing,v4,Config.Has,Arm.hasA,Arm.hasB,Arm.hasC,Arm.hasLeaf,Arm.size,indicator]
  unfold vertexCard count vertices Config.rank
  rw [total_cons, total_append, total_append, hc, h2, h3, h4]
  omega

private noncomputable def readArm (a b c d : Prop) : Arm := by
  classical
  exact if a then if c then .ac else if d then .al else .a
    else if b then if d then .bl else .b
    else if c then .c else if d then .leaf else .empty

private theorem readArm_has (a b c d : Prop)
    (hab : a → b → False) (hbc : b → c → False) (hcd : c → d → False) :
    ((readArm a b c d).hasA ↔ a) ∧ ((readArm a b c d).hasB ↔ b) ∧
    ((readArm a b c d).hasC ↔ c) ∧ ((readArm a b c d).hasLeaf ↔ d) := by
  classical
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> by_cases hd : d <;>
    simp_all [readArm,Arm.hasA,Arm.hasB,Arm.hasC,Arm.hasLeaf]

noncomputable def encode (S : VertexSet n h q) : Config n h q := by
  classical
  exact ⟨decide (S .centre),
    fun i => readArm (S (.s1 i)) (S (.s2 i)) False False,
    fun i => readArm (S (.t1 i)) (S (.t2 i)) (S (.t3 i)) False,
    fun i => readArm (S (.q1 i)) (S (.q2 i)) (S (.q3 i)) (S (.q4 i))⟩

private theorem enc_short (S : VertexSet n h q) (hi : IndependentSet S) (i : Fin h) :
    (((encode S).short i).hasA ↔ S (.s1 i)) ∧ (((encode S).short i).hasB ↔ S (.s2 i)) ∧
      ¬ ((encode S).short i).hasC ∧ ¬ ((encode S).short i).hasLeaf := by
  simpa [encode] using
    (readArm_has (S (.s1 i)) (S (.s2 i)) False False
      (fun h₁ h₂ => hi (.s1 i) (.s2 i) h₁ h₂ rfl) (fun _ h => h) (fun h _ => h))

private theorem enc_triple (S : VertexSet n h q) (hi : IndependentSet S) (i : Fin n) :
    (((encode S).triple i).hasA ↔ S (.t1 i)) ∧ (((encode S).triple i).hasB ↔ S (.t2 i)) ∧
      (((encode S).triple i).hasC ↔ S (.t3 i)) ∧ ¬ ((encode S).triple i).hasLeaf := by
  simpa [encode] using
    (readArm_has (S (.t1 i)) (S (.t2 i)) (S (.t3 i)) False
      (fun h₁ h₂ => hi (.t1 i) (.t2 i) h₁ h₂ rfl)
      (fun h₁ h₂ => hi (.t2 i) (.t3 i) h₁ h₂ rfl) (fun _ h => h))

private theorem enc_quad (S : VertexSet n h q) (hi : IndependentSet S) (i : Fin q) :
    (((encode S).quad i).hasA ↔ S (.q1 i)) ∧ (((encode S).quad i).hasB ↔ S (.q2 i)) ∧
      (((encode S).quad i).hasC ↔ S (.q3 i)) ∧ (((encode S).quad i).hasLeaf ↔ S (.q4 i)) :=
  readArm_has _ _ _ _ (fun h₁ h₂ => hi (.q1 i) (.q2 i) h₁ h₂ rfl) (fun h₁ h₂ => hi (.q2 i) (.q3 i) h₁ h₂ rfl)
    (fun h₁ h₂ => hi (.q3 i) (.q4 i) h₁ h₂ rfl)

theorem encode_has (S : VertexSet n h q) (hi : IndependentSet S) (v : Vertex n h q) :
    (encode S).Has v ↔ S v := by
  cases v with
  | centre => classical simp [encode, Config.Has]
  | s1 i => exact (enc_short S hi i).1
  | s2 i => exact (enc_short S hi i).2.1
  | t1 i => exact (enc_triple S hi i).1
  | t2 i => exact (enc_triple S hi i).2.1
  | t3 i => exact (enc_triple S hi i).2.2.1
  | q1 i => exact (enc_quad S hi i).1
  | q2 i => exact (enc_quad S hi i).2.1
  | q3 i => exact (enc_quad S hi i).2.2.1
  | q4 i => exact (enc_quad S hi i).2.2.2

theorem encode_independent (S : VertexSet n h q) (hi : IndependentSet S) :
    (encode S).Independent := by
  refine ⟨fun i => (enc_short S hi i).2.2, fun i => (enc_triple S hi i).2.2.2,?_⟩
  intro hcentre
  have hc := (encode_has S hi .centre).mp hcentre
  exact ⟨fun i ha => hi _ _ hc ((enc_short S hi i).1.mp ha) trivial,
    fun i ha => hi _ _ hc ((enc_triple S hi i).1.mp ha) trivial,
    fun i ha => hi _ _ hc ((enc_quad S hi i).1.mp ha) trivial⟩

theorem encode_rank (S : VertexSet n h q) (hi : IndependentSet S) :
    (encode S).rank = vertexCard S := by
  rw [← rank_vertexCard _ (encode_independent S hi)]
  exact count_congr (fun v _ => encode_has S hi v)

private theorem arm_eq_of_has {A B : Arm} (ha : A.hasA ↔ B.hasA) (hb : A.hasB ↔ B.hasB)
    (hc : A.hasC ↔ B.hasC) (hd : A.hasLeaf ↔ B.hasLeaf) : A = B := by
  cases A <;> cases B <;> simp_all [Arm.hasA,Arm.hasB,Arm.hasC,Arm.hasLeaf]

theorem has_injective {A B : Config n h q} (ha : A.Independent) (hb : B.Independent)
    (he : ∀ v, A.Has v ↔ B.Has v) : A = B := by
  have hc := he .centre
  change (A.centre = true ↔ B.centre = true) at hc
  have hcentre : A.centre = B.centre := by
    cases ha : A.centre <;> cases hb : B.centre <;> simp [ha,hb] at hc ⊢
  apply Config.eq_of_data hcentre
  · intro i
    exact arm_eq_of_has (he (.s1 i)) (he (.s2 i))
      ⟨fun h => False.elim ((ha.1 i).1 h), fun h => False.elim ((hb.1 i).1 h)⟩
      ⟨fun h => False.elim ((ha.1 i).2 h), fun h => False.elim ((hb.1 i).2 h)⟩
  · intro i
    exact arm_eq_of_has (he (.t1 i)) (he (.t2 i)) (he (.t3 i))
      ⟨fun h => False.elim ((ha.2.1 i) h), fun h => False.elim ((hb.2.1 i) h)⟩
  · intro i
    exact arm_eq_of_has (he (.q1 i)) (he (.q2 i)) (he (.q3 i)) (he (.q4 i))

noncomputable def vertexStar (r : Nat) (v : Vertex n h q) : List (VertexSet n h q) :=
  (star r v).map Config.Has

theorem vertexStar_nodup (r : Nat) (v : Vertex n h q) : (vertexStar r v).Nodup :=
  nodup_map_on _ (star_nodup r v) (fun _ hm _ hn he =>
    has_injective (star_mem.mp hm).1 (star_mem.mp hn).1 (fun i =>
      Iff.of_eq (congrArg (fun f => f i) he)))

theorem vertexStar_mem (r : Nat) (v : Vertex n h q) (A : VertexSet n h q) :
    A ∈ vertexStar r v ↔ IndependentSet A ∧ vertexCard A = r ∧ A v := by
  constructor
  · intro hm
    obtain ⟨X,hX,rfl⟩ := List.mem_map.mp hm
    obtain ⟨hi,hr,hv⟩ := star_mem.mp hX
    exact ⟨independent_has X hi,(rank_vertexCard X hi).trans hr,hv⟩
  · rintro ⟨hi,hr,hv⟩
    have hm : encode A ∈ star r v := star_mem.mpr
      ⟨encode_independent A hi,(encode_rank A hi).trans hr,(encode_has A hi v).mpr hv⟩
    exact List.mem_map.mpr ⟨encode A,hm,funext fun u => propext (encode_has A hi u)⟩

end Mixed

