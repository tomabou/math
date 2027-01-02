import NR15.Flag.Relay
import NR53.Digits

/-! Hiding solver-internal sizes from the callers. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Relay
open NR53 NR15.Run Finset NR15.Root NR15.Root.Loom NR15.Root.Flag
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {ι : Type} {T : ι → ℝ} {n : ℕ} {t : ℝ}


open NR15.Root.TF
variable {I : Type} [Fintype I] [DecidableEq I] {K : Matrix I I F}
    {h : I → I} {f : I → F} {ρ : I → ℕ} {G : Finset I} {χ : I → Bool}
    {e : I → ℕ} {p : I → ℤ} {a Z : ℕ} {w : Sequence I F} {v : I → I → F}
    {y : Package F} {x : Input F}

theorem scale_le (n : ℕ) : 4 ≤ NR15.Root.TF.scale n := by
  have p := Nat.one_le_pow 6 (logFactor (n+1)) (logFactor_pos _)
  exact (show 4 ≤ 2^30 by decide).trans (Nat.le_mul_of_pos_right _ p)

theorem beyond (G : Finset I) (χ : I → Bool) (n : ℕ) :
    NR15.Root.TF.mass G χ ≤ fee G χ n :=
  Nat.le_mul_of_pos_right _ ((show 0 < 4 by decide).trans_le (scale_le n))

theorem above (G : Finset I) (χ : I → Bool) (n : ℕ) :
    Fintype.card I + 1 ≤ fee G χ n :=
  (Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ (darkQuota χ G))).trans
    ((Nat.le_add_right _ _).trans (beyond G χ n))

theorem covers (G : Finset I) (χ : I → Bool) (n : ℕ) :
    Fintype.card I * (2 * darkQuota χ G+4) ≤ fee G χ n := by
  have r : Fintype.card I * (darkQuota χ G+1) ≤ NR15.Root.TF.mass G χ :=
    (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans (Nat.le_add_right _ _)
  have q := Nat.mul_le_mul r (scale_le n)
  rw [Nat.mul_assoc] at q
  exact (Nat.mul_le_mul_left _ (by omega)).trans q

theorem cost (t : Sized x (fee G χ n:ℝ))
    (p : Reply K h f ρ G e χ p a w v y Z)
    (b : ∀ i < Wires.len y.1.1, (Wires.arms y.1 i).1 ≤ 2 * darkQuota χ G+4) :
    Cost x y (2 * darkQuota χ G+4) (fee G χ n:ℝ) := by
  have l : Wires.len y.1.1 ≤ Fintype.card I :=
    p.valid.correct.size.trans_le (Nat.le_of_succ_le p.accepted.size.le)
  refine ⟨t,by omega,?_,?_,b⟩
  · exact_mod_cast (Nat.mul_le_mul_right _ l).trans (covers G χ n)
  rw [p.valid.small.other.2]
  have m := card_le_card (sdiff_subset (s:=range (Wires.len y.1.1))
    (t:=(G.filter fun i => !(Wires.odd y.1 (e i))).image (Wires.unit y.1 ∘ e)))
  rw [card_range] at m
  exact Nat.cast_le.mpr (m.trans (l.trans ((Nat.le_succ _).trans (above G χ n))))

end NR15.Flag.Ordered.Relay

