import Mathlib

/- Specification only. Copied from archived Round13 candidate conclusion;
   validate against pinned official Erdős 324 declaration in TARGET task.
   No theorem is asserted, no axiom or sorry. Do not use as evidence of a proof. -/
namespace JSP000270
open Polynomial

def Target : Prop :=
  ∃ f : ℤ[X], {(a,b) : ℕ × ℕ | a < b}.InjOn
    (fun (a,b) => f.eval (a : ℤ) + f.eval (b : ℤ))
end JSP000270
