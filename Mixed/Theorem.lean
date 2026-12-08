module

public import Mixed.Maximal
public import Mixed.Normalize
public import Mixed.Shortening
public import Mixed.Weighted

@[expose] public section

namespace Mixed
open PairSeat (nodup_map_on)

/-- The induction maintains the number of three- and four-edge arms, not
the total number of arms, in the rank restriction. -/
theorem configuration_bound {n h q r : Nat} (hr : 1 ≤ r) (hb : 2*r ≤ n+q+1)
    (F : Family n h q) (hg : Good F r) (j : Fin n) :
    F.length ≤ (star r (.t3 j) : Family n h q).length := by
  induction q generalizing n h r with
  | zero =>
    have hbase : 2*r ≤ n+1 := by omega
    obtain ⟨G,hG,hGind,hlen,hproj⟩ := normalize_base hg hbase
    rw [← hlen]
    exact bound_base hG hGind hbase hproj j
  | succ q ih =>
    by_cases h1 : r = 1
    · subst r
      exact rank_one_bound hg j
    · have h2 : 2 ≤ r := by omega
      obtain ⟨G,H,hG,hH,hlen⟩ := shorten_step hg h2
      have hGbound : G.length ≤ (star r (.t3 j.succ) : Family (n+1) h q).length :=
        ih (n := n+1) (h := h) (r := r) hr (by omega) G hG j.succ
      have hHbound : H.length ≤ (star (r-1) (.t3 j) : Family n (h+1) q).length :=
        ih (n := n) (h := h+1) (r := r-1) (by omega) (by omega) H hH j
      rw [hlen, shorten_star (h := h) (q := q) r h2 j]
      exact Nat.add_le_add hGbound hHbound

/-- For the actual spider with p three-edge and q four-edge arms,
any fixed three-edge leaf attains the non-strict Holroyd–Talbot bound. -/
theorem graph_holroydTalbot {p q r : Nat} (_hp : 1 ≤ p) (_hq : 1 ≤ q) (hr : 1 ≤ r)
    (hb : r ≤ (p+q+1)/2) (F : List (VertexSet p 0 q)) (hF : F.Nodup)
    (hind : ∀ A ∈ F, IndependentSet A ∧ vertexCard A = r)
    (hint : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → ∃ v, A v ∧ B v) (j : Fin p) :
    F.length ≤ (vertexStar r (.t3 j) : List (VertexSet p 0 q)).length := by
  let G := F.map encode
  have hG : G.Nodup := nodup_map_on encode hF (fun A hA B hB he =>
    funext (fun v => propext ((encode_has A (hind A hA).1 v).symm.trans
      (he ▸ encode_has B (hind B hB).1 v))))
  have hgood := family_good hr hG (by
    intro X hX
    obtain ⟨A,hA,rfl⟩ := List.mem_map.mp hX
    exact ⟨encode_independent A (hind A hA).1, (encode_rank A (hind A hA).1).trans (hind A hA).2⟩) (by
    intro X hX Y hY hne
    obtain ⟨A,hA,rfl⟩ := List.mem_map.mp hX
    obtain ⟨B,hB,rfl⟩ := List.mem_map.mp hY
    obtain ⟨v,hvA,hvB⟩ := hint A hA B hB (fun e => hne (congrArg encode e))
    exact ⟨v,(encode_has A (hind A hA).1 v).mpr hvA,(encode_has B (hind B hB).1 v).mpr hvB⟩)
  have hc := configuration_bound hr (by omega) G hgood j
  simpa only [G, vertexStar, List.length_map] using hc

theorem graph_short_leaf_star_maximum {p q r : Nat} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hb : r ≤ (p+q+1)/2) (v : Vertex p 0 q) (j : Fin p) :
    (vertexStar r v).length ≤ (vertexStar r (.t3 j) : List (VertexSet p 0 q)).length := by
  apply graph_holroydTalbot hp hq hr hb _ (vertexStar_nodup r v)
  · intro A hA
    have hh := (vertexStar_mem r v A).mp hA
    exact ⟨hh.1,hh.2.1⟩
  · intro A hA B hB _
    exact ⟨v,((vertexStar_mem r v A).mp hA).2.2,((vertexStar_mem r v B).mp hB).2.2⟩

theorem graph_short_leaf_attains (p q r : Nat) (j : Fin p) :
    ∃ F : List (VertexSet p 0 q), F.Nodup ∧
      (∀ A ∈ F, IndependentSet A ∧ vertexCard A = r) ∧
      (∀ A ∈ F, ∀ B ∈ F, ∃ v, A v ∧ B v) ∧
      F.length = (vertexStar r (.t3 j) : List (VertexSet p 0 q)).length := by
  let v : Vertex p 0 q := .t3 j
  exact ⟨vertexStar r v, vertexStar_nodup r v,
    fun A hA => ⟨((vertexStar_mem r v A).mp hA).1,((vertexStar_mem r v A).mp hA).2.1⟩,
    fun A hA B hB => ⟨v,((vertexStar_mem r v A).mp hA).2.2,((vertexStar_mem r v B).mp hB).2.2⟩,
    rfl⟩

end Mixed
