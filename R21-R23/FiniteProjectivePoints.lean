import PrimitiveAnyRatio

namespace JSP000270.Round22
open JSP000270.Round18 JSP000270.Round21

/-- Positive integral representatives of rational projective points.
No coprimality or uniqueness of representatives is needed. -/
structure PositivePoint where
  value : Fin 4 → Nat
  positive : ∀ i, 0 < value i

/-- The cross-multiplication equations are invariant under rescaling either
representative. The input tuple is raised coordinatewise to the power k. -/
def PositivePoint.contains (P : PositivePoint) (x : Fin 4 → Nat) (k : Nat) : Prop :=
  ∀ i j : Fin 4, (x i)^k * P.value j = (x j)^k * P.value i

def PositivePoint.ratio (P : PositivePoint) : RatioLocus where
  i := 0
  j := 1
  p := P.value 0
  q := P.value 1
  hij := by decide
  hp := P.positive 0
  hq := P.positive 1

theorem point_implies_ratio (P : PositivePoint) (x : Fin 4 → Nat) (k : Nat)
    (h : P.contains x k) : P.ratio.holds x k := h 0 1

def PrimitivePointCover (ps : List PositivePoint) (K : Nat) : Prop :=
  ∀ k a b c d : Nat, K ≤ k → k ≠ 0 → 0 < a → a < b → 0 < c → c < d →
    (∀ g : Nat, 1 < g → ¬ (g ∣ a ∧ g ∣ b ∧ g ∣ c ∧ g ∣ d)) →
    a^k+b^k=c^k+d^k → (a ≠ c ∨ b ≠ d) →
    ∃ P ∈ ps, P.contains (coords a b c d) k

theorem finite_points_to_ratio_cover (ps : List PositivePoint) (K : Nat)
    (cover : PrimitivePointCover ps K) : PrimitiveAnyRatioCover (ps.map PositivePoint.ratio) K := by
  intro k a b c d hK hk ha hab hc hcd hp he hn
  obtain ⟨P, hm, hP⟩ := cover k a b c d hK hk ha hab hc hcd hp he hn
  exact ⟨P.ratio, List.mem_map.mpr ⟨P, hm, rfl⟩, point_implies_ratio P _ k hP⟩

theorem finite_points_eventually_shifted_sidon (ps : List PositivePoint) (K : Nat)
    (cover : PrimitivePointCover ps K) :
    ∀ k : Nat, max 1 (max K (coeffBound (ps.map PositivePoint.ratio))) ≤ k →
      ∀ a b c d : Nat, a < b → c < d →
      (a+1)^k+(b+1)^k=(c+1)^k+(d+1)^k → a=c ∧ b=d :=
  primitive_any_ratio_eventually_shifted_sidon _ K (finite_points_to_ratio_cover ps K cover)

#print axioms point_implies_ratio
#print axioms finite_points_to_ratio_cover
#print axioms finite_points_eventually_shifted_sidon
end JSP000270.Round22
