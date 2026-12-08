module

public import Mixed.GraphModel

@[expose] public section

namespace Mixed
open PairSeat (count indicator total total_const total_add total_mono length_indices indices
  count_once nodup_indices nodup_map_on mem_indices length_le_of_subset)

theorem vertexCard_ge_two {S : VertexSet n h q} {u v : Vertex n h q}
    (hu : S u) (hv : S v) (hne : u ≠ v) : 2 ≤ vertexCard S := by
  classical
  have hh : total (vertices n h q) (fun x => indicator (x = u) + indicator (x = v)) ≤ vertexCard S := by
    unfold vertexCard count
    apply total_mono
    intro x _
    by_cases h : x = u
    · subst x
      simp [indicator,hu,hne]
    · by_cases hv' : x = v
      · subst x
        simp [indicator,h,hv]
      · simp [indicator,h,hv']
  have hu' := count_once (vertices_nodup n h q) (vertex_mem u)
  have hv' := count_once (vertices_nodup n h q) (vertex_mem v)
  rw [total_add] at hh
  change count (vertices n h q) (· = u) + count (vertices n h q) (· = v) ≤ vertexCard S at hh
  simpa only [hu',hv'] using hh

theorem rank_one_bound {F : Family n h q} (hg : Good F 1) (j : Fin n) :
    F.length ≤ (star 1 (.t3 j) : Family n h q).length := by
  classical
  have same (A B : Config n h q) (hA : A ∈ F) (hB : B ∈ F) : A = B := by
    have ha := hg.2.1 A hA
    have hb := hg.2.1 B hB
    obtain ⟨v,hvA,hvB⟩ := hg.2.2 A hA B hB
    have eq (X : Config n h q) (hi : X.Independent ∧ X.rank = 1) (hv : X.Has v)
        (w : Vertex n h q) (hw : X.Has w) : w = v := by
      by_cases he : w = v
      · exact he
      · have ht := vertexCard_ge_two hw hv he
        rw [rank_vertexCard X hi.1,hi.2] at ht
        omega
    apply has_injective ha.1 hb.1
    intro w
    exact ⟨fun h => (eq A ha hvA w h).symm ▸ hvB, fun h => (eq B hb hvB w h).symm ▸ hvA⟩
  have hlen : F.length ≤ 1 := by
    cases he : F with
    | nil => simp
    | cons A rest =>
      have hA : A ∈ F := he.symm ▸ List.Mem.head _
      exact length_le_of_subset (he ▸ hg.1) (ys := [A]) (fun B hB => by
        have hs := same B A (he.symm ▸ hB) hA
        exact hs.symm ▸ List.Mem.head [])
  let S : VertexSet n h q := fun v => v = .t3 j
  have hi : IndependentSet S := by
    intro u v hu hv
    change u = .t3 j at hu
    change v = .t3 j at hv
    subst u; subst v
    exact id
  have hr : vertexCard S = 1 := count_once (vertices_nodup n h q) (vertex_mem (.t3 j))
  have hs : encode S ∈ star 1 (.t3 j) :=
    star_mem.mpr ⟨encode_independent S hi,(encode_rank S hi).trans hr,(encode_has S hi _).mpr rfl⟩
  apply Nat.le_trans hlen
  exact length_le_of_subset (xs := [encode S]) (by simp) (fun A h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    exact h.symm ▸ hs)

def GraphMaximalIndependent (S : VertexSet n h q) : Prop :=
  IndependentSet S ∧ ∀ v, ¬ S v → ∃ u, S u ∧ Edge u v

private theorem maximal_short_nonempty {A : Config n h q} (hi : GraphMaximalIndependent A.Has)
    (i : Fin h) : A.short i ≠ .empty := by
  intro he
  obtain ⟨u,hu,hedge⟩ := hi.2 (.s2 i) (by simp [Config.Has,he,Arm.hasB])
  cases u <;> simp only [Edge] at hedge
  subst_vars
  simp [Config.Has,he,Arm.hasA] at hu

private theorem maximal_triple_nonempty {A : Config n h q} (hi : GraphMaximalIndependent A.Has)
    (i : Fin n) : A.triple i ≠ .empty := by
  intro he
  obtain ⟨u,hu,hedge⟩ := hi.2 (.t3 i) (by simp [Config.Has,he,Arm.hasC])
  cases u <;> simp only [Edge] at hedge
  subst_vars
  simp [Config.Has,he,Arm.hasB] at hu

private theorem maximal_quad_nonempty {A : Config n h q} (hi : GraphMaximalIndependent A.Has)
    (i : Fin q) : A.quad i ≠ .empty := by
  intro he
  obtain ⟨u,hu,hedge⟩ := hi.2 (.q4 i) (by simp [Config.Has,he,Arm.hasLeaf])
  cases u <;> simp only [Edge] at hedge
  subst_vars
  simp [Config.Has,he,Arm.hasC] at hu

private theorem maximal_quad_two {A : Config n h q} (hi : GraphMaximalIndependent A.Has)
    (hroot : A.centre = false) (i : Fin q) : 2 ≤ (A.quad i).size := by
  have impossible (v : Vertex n h q) (hv : ¬ A.Has v)
      (hd : ∀ u, Edge u v → ¬ A.Has u) : False := by
    obtain ⟨u,hu,he⟩ := hi.2 v hv
    exact hd u he hu
  cases hcase : A.quad i
  · exact False.elim (maximal_quad_nonempty hi i hcase)
  · apply False.elim
    apply impossible (.q3 i) (by simp [Config.Has,hcase,Arm.hasC])
    intro u he
    cases u <;> simp only [Edge] at he
    all_goals subst_vars; simp [Config.Has,hcase,Arm.hasB,Arm.hasLeaf]
  · apply False.elim
    apply impossible (.q4 i) (by simp [Config.Has,hcase,Arm.hasLeaf])
    intro u he
    cases u <;> simp only [Edge] at he
    subst_vars
    simp [Config.Has,hcase,Arm.hasC]
  · apply False.elim
    apply impossible (.q1 i) (by simp [Config.Has,hcase,Arm.hasA])
    intro u he
    cases u <;> simp only [Edge] at he
    · simp [Config.Has,hroot]
    · subst_vars; simp [Config.Has,hcase,Arm.hasB]
  · apply False.elim
    apply impossible (.q1 i) (by simp [Config.Has,hcase,Arm.hasA])
    intro u he
    cases u <;> simp only [Edge] at he
    · simp [Config.Has,hroot]
    · subst_vars; simp [Config.Has,hcase,Arm.hasB]
  all_goals decide

private theorem size_one_of_nonempty {state : Arm} (h : state ≠ .empty) : 1 ≤ state.size := by
  cases state <;> simp_all [Arm.size]

theorem maximal_config_rank_lower {A : Config n h q} (hq : 1 ≤ q)
    (hi : GraphMaximalIndependent A.Has) : n+h+q+1 ≤ A.rank := by
  have hs := total_mono (xs := indices h) (f := fun _ => 1)
    (g := fun i => (A.short i).size) (fun i _ => size_one_of_nonempty (maximal_short_nonempty hi i))
  have ht := total_mono (xs := indices n) (f := fun _ => 1)
    (g := fun i => (A.triple i).size) (fun i _ => size_one_of_nonempty (maximal_triple_nonempty hi i))
  rw [total_const,length_indices,Nat.mul_one] at hs ht
  by_cases hc : A.centre = true
  · have hh := total_mono (xs := indices q) (f := fun _ => 1)
      (g := fun i => (A.quad i).size) (fun i _ => size_one_of_nonempty (maximal_quad_nonempty hi i))
    rw [total_const,length_indices,Nat.mul_one] at hh
    unfold Config.rank
    rw [hc]
    change n+h+q+1 ≤ 1 + _ + _ + _
    omega
  · have hh := total_mono (xs := indices q) (f := fun _ => 2)
      (g := fun i => (A.quad i).size)
      (fun i _ => maximal_quad_two hi (Bool.eq_false_iff.mpr hc) i)
    rw [total_const,length_indices] at hh
    unfold Config.rank
    omega

/-- All two- and three-edge arms count once, and every four-edge arm counts
once, plus one for the centre. When the centre is absent a four-edge arm
costs at least two vertices, giving the same lower bound for q positive. -/
theorem graph_minimum_maximal_independent_rank (n h q : Nat) (hq : 1 ≤ q) :
    (∀ S : VertexSet n h q, GraphMaximalIndependent S → n+h+q+1 ≤ vertexCard S) ∧
    ∃ S : VertexSet n h q, GraphMaximalIndependent S ∧ vertexCard S = n+h+q+1 := by
  constructor
  · intro S h
    have hm : GraphMaximalIndependent (encode S).Has := by
      refine ⟨independent_has _ (encode_independent S h.1),?_⟩
      intro v hv
      obtain ⟨u,hu,he⟩ := h.2 v (fun hv' => hv ((encode_has S h.1 v).mpr hv'))
      exact ⟨u,(encode_has S h.1 u).mpr hu,he⟩
    rw [← encode_rank S h.1]
    exact maximal_config_rank_lower hq hm
  · let A : Config n h q := ⟨true,fun _ => .b,fun _ => .b,fun _ => .c⟩
    have hi : A.Independent := by
      simp [Config.Independent,A,Arm.hasA,Arm.hasC,Arm.hasLeaf]
    refine ⟨A.Has,⟨independent_has A hi,?_⟩,?_⟩
    · intro v hv
      cases v with
      | centre => exact False.elim (hv rfl)
      | s1 i => exact ⟨.s2 i,trivial,rfl⟩
      | s2 i => exact False.elim (hv trivial)
      | t1 i => exact ⟨.t2 i,trivial,rfl⟩
      | t2 i => exact False.elim (hv trivial)
      | t3 i => exact ⟨.t2 i,trivial,rfl⟩
      | q1 i => exact ⟨.centre,rfl,trivial⟩
      | q2 i => exact ⟨.q3 i,trivial,rfl⟩
      | q3 i => exact False.elim (hv trivial)
      | q4 i => exact ⟨.q3 i,trivial,rfl⟩
    · rw [rank_vertexCard A hi]
      change 1 + total (indices h) (fun _ => 1) +
        total (indices n) (fun _ => 1) + total (indices q) (fun _ => 1) = n+h+q+1
      simp only [PairSeat.total_one,length_indices]
      omega

end Mixed
