import Rank2.Abstract.Scale
import Rank2.FiniteHeight.Spec

/-! The only use of the abstract gauge in program generation.
Universal guarantees imply the existence of a finite certificate. -/
set_option autoImplicit false
namespace Rank2.Synth
open Pencil

variable {n p m a b : ℕ} {K : Type} [Field K] {full : Bool}

theorem bounded_input [CharZero K] (x : ℕ → K) (a n p m : ℕ) :
    InputBound (some (scale x a)) 1 (table n p m x) := by
  have h (i : ℕ) : height (some (scale x a)) (x i) ≤ 1 :=
    charge_le (Integral.var x i).fraction a
  exact ⟨fun i j => h (coords n p m (.inl (i,j))).val,
    fun i q => h (coords n p m (.inr (.inl (q.1,i,q.2)))).val,
    fun q j => h (coords n p m (.inr (.inr (q.1,q.2,j)))).val⟩

theorem Compatible.certified {t : Candidate n p m} (ht : Compatible full t a) (hab : a ≤ b) :
    Approved full t b := by
  apply ht.approved hab
  intro K _ _ x
  exact ⟨some (scale x b),bounded_input x b n p m,fun _ h => charge_iff.mp h⟩

end Rank2.Synth
