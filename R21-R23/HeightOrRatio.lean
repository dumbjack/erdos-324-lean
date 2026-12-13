import PrimitiveAnyRatio

namespace JSP000270.Round23
open JSP000270.Round18 JSP000270.Round21 JSP000270.Round15

/-- Multiplicative height bound in terms of the product of positive bases.
This is a deliberately explicit natural-number interface, not an assertion
that the upstream height machine has established it. -/
def ProductHeightBound (C s k a b c d : Nat) : Prop :=
  (max b d)^k ≤ C * (a*b*c*d)^s

theorem product_le_max_pow_four (a b c d : Nat) (hab : a < b) (hcd : c < d) :
    a*b*c*d ≤ (max b d)^4 := by
  let H := max b d
  have hb : b ≤ H := Nat.le_max_left _ _
  have hd : d ≤ H := Nat.le_max_right _ _
  have ha : a ≤ H := Nat.le_trans (Nat.le_of_lt hab) hb
  have hc : c ≤ H := Nat.le_trans (Nat.le_of_lt hcd) hd
  have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc) hd
  simpa [H, Nat.pow_succ] using h

theorem product_height_excluded (C s k a b c d : Nat)
    (ha : 0 < a) (hab : a < b) (hcd : c < d)
    (hk : C+4*s < k) : ¬ ProductHeightBound C s k a b c d := by
  intro h
  let H := max b d
  have hH : 1 < H := Nat.lt_of_lt_of_le (by omega : 1 < b) (Nat.le_max_left _ _)
  have hC : C ≤ H^C := Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
    (Nat.pow_le_pow_left (by omega : 2 ≤ H) C)
  have hp : a*b*c*d ≤ H^4 := product_le_max_pow_four a b c d hab hcd
  have hprod : (a*b*c*d)^s ≤ (H^4)^s := Nat.pow_le_pow_left hp s
  have hupper : H^k ≤ H^(C+4*s) := calc
    H^k ≤ C * (a*b*c*d)^s := h
    _ ≤ H^C * (H^4)^s := Nat.mul_le_mul hC hprod
    _ = H^(C+4*s) := by rw [Nat.pow_add, Nat.pow_mul]
  exact Nat.not_le_of_gt (Nat.pow_lt_pow_right hH hk) hupper

/-- The remaining upstream obligation may be a dichotomy: each genuine
primitive collision either has the uniform product-height bound or lies
on one of finitely many fixed positive ratio loci. -/
def HeightOrRatioCover (ls : List RatioLocus) (K C s : Nat) : Prop :=
  ∀ k a b c d : Nat, K ≤ k → k ≠ 0 → 0 < a → a < b → 0 < c → c < d →
    (∀ g : Nat, 1 < g → ¬ (g ∣ a ∧ g ∣ b ∧ g ∣ c ∧ g ∣ d)) →
    a^k+b^k=c^k+d^k → (a ≠ c ∨ b ≠ d) →
    ProductHeightBound C s k a b c d ∨ ∃ L ∈ ls, L.holds (coords a b c d) k

theorem height_or_ratio_eventually_shifted_sidon (ls : List RatioLocus) (K C s : Nat)
    (cover : HeightOrRatioCover ls K C s) :
    ∀ k : Nat, max (max 1 (max K (coeffBound ls))) (C+4*s+1) ≤ k →
      ∀ a b c d : Nat, a < b → c < d →
      (a+1)^k+(b+1)^k=(c+1)^k+(d+1)^k → a=c ∧ b=d := by
  intro k hk
  have hbase : max 1 (max K (coeffBound ls)) ≤ k := Nat.le_trans (Nat.le_max_left _ _) hk
  have hheight : C+4*s < k := by
    have hh := Nat.le_trans (Nat.le_max_right (max 1 (max K (coeffBound ls))) (C+4*s+1)) hk
    omega
  have hK : K ≤ k := Nat.le_trans (Nat.le_max_left K (coeffBound ls))
    (Nat.le_trans (Nat.le_max_right 1 _) hbase)
  have hcover : PrimitiveAnyRatioCover ls (max K (C+4*s+1)) := by
    intro n a b c d hn h0 ha hab hc hcd hp he hne
    have hKn : K ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
    have hn' : C+4*s < n := by
      have hh := Nat.le_trans (Nat.le_max_right K (C+4*s+1)) hn
      omega
    rcases cover n a b c d hKn h0 ha hab hc hcd hp he hne with h | h
    · exact False.elim (product_height_excluded C s n a b c d ha hab hcd hn' h)
    · exact h
  apply primitive_any_ratio_eventually_shifted_sidon ls (max K (C+4*s+1)) hcover k
  have h1 : 1 ≤ k := Nat.le_trans (Nat.le_max_left _ _) hbase
  have hB : coeffBound ls ≤ k := Nat.le_trans (Nat.le_max_right K _) (Nat.le_trans (Nat.le_max_right 1 _) hbase)
  exact Nat.max_le.mpr ⟨h1, Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hK, by omega⟩, hB⟩⟩

#print axioms product_le_max_pow_four
#print axioms product_height_excluded
#print axioms height_or_ratio_eventually_shifted_sidon
end JSP000270.Round23
