module

public import Mixed.Theorem

public section

namespace Mixed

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
  exact ⟨vertexStar r (.t3 j), vertexStar_nodup r (.t3 j), vertexStar_mem r (.t3 j),
    graph_holroydTalbot hp hq hr hb F hF hind hint j⟩

end Mixed
