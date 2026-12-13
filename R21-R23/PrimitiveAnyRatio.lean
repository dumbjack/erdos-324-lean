import CollisionRatioBridge
import PositiveClosure

namespace JSP000270.Round21
open JSP000270.Round18 JSP000270.Round15

/-- Only primitive collisions, and only exponents at least K, need to be
covered. Each exceptional locus may choose its own pair of distinct indices. -/
def PrimitiveAnyRatioCover (ls : List RatioLocus) (K : Nat) : Prop :=
  ∀ k a b c d : Nat, K ≤ k → k ≠ 0 → 0 < a → a < b → 0 < c → c < d →
    (∀ g : Nat, 1 < g → ¬ (g ∣ a ∧ g ∣ b ∧ g ∣ c ∧ g ∣ d)) →
    a^k+b^k=c^k+d^k → (a ≠ c ∨ b ≠ d) →
    ∃ L ∈ ls, L.holds (coords a b c d) k

theorem coords_positive (a b c d : Nat) (ha : 0 < a) (hab : a < b)
    (hc : 0 < c) (hcd : c < d) : ∀ i : Fin 4, 0 < coords a b c d i := by
  intro i
  have hi : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
  rcases hi with hi|hi|hi|hi <;> simp [coords,hi] <;> omega

theorem primitive_any_ratio_positive_sidon (ls : List RatioLocus) (K k : Nat)
    (cover : PrimitiveAnyRatioCover ls K) (hk : k ≠ 0)
    (hK : K ≤ k) (hB : coeffBound ls ≤ k) : PositiveSidon k := by
  apply positive_primitive_implies_all k
  intro a b c d ha hab hc hcd hp he
  by_cases hac : a = c
  · have hpow : b^k = d^k := by rw [hac] at he; omega
    exact ⟨hac, power_injective k b d hk hpow⟩
  · obtain ⟨L, hm, hL⟩ := cover k a b c d hK hk ha hab hc hcd hp he (Or.inl hac)
    exact False.elim (finite_ratio_cover_avoided ls _ k hB
      (coords_positive a b c d ha hab hc hcd)
      (collision_coords_injective k a b c d hk hab hcd he (Or.inl hac)) L hm hL)

theorem primitive_any_ratio_eventually_shifted_sidon (ls : List RatioLocus) (K : Nat)
    (cover : PrimitiveAnyRatioCover ls K) :
    ∀ k : Nat, max 1 (max K (coeffBound ls)) ≤ k →
      ∀ a b c d : Nat, a < b → c < d →
      (a+1)^k+(b+1)^k=(c+1)^k+(d+1)^k → a=c ∧ b=d := by
  intro k hk
  apply shifted_sidon k
  apply primitive_any_ratio_positive_sidon ls K k cover
  · have h := Nat.le_trans (Nat.le_max_left 1 (max K (coeffBound ls))) hk
    omega
  · exact Nat.le_trans (Nat.le_max_left K (coeffBound ls)) (Nat.le_trans (Nat.le_max_right 1 _) hk)
  · exact Nat.le_trans (Nat.le_max_right K (coeffBound ls)) (Nat.le_trans (Nat.le_max_right 1 _) hk)

#print axioms coords_positive
#print axioms primitive_any_ratio_positive_sidon
#print axioms primitive_any_ratio_eventually_shifted_sidon
end JSP000270.Round21
