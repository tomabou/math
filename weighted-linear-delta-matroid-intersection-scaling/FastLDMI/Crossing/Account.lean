import FastLDMI.Crossing.Strict

open Finset Matrix LDMI Sum
open scoped Matrix
namespace FastLDMI.Crossing
open Numeric.Entry Numeric.Entry.Cone Arbor Unroll
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {k : ℕ}
  {P : Input V K} {U Z : Finset V} {s : Fin k → Event V K}
  {a b : Fin k} {i j x y : V} {n : Fin (k+1)}


open scoped symmDiff
variable {T I : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
  {S : Chart T I K} {t : Finset T} {d : Finset I} {B : Mat (Axes T I) K} {a₀ : ℕ}
  {D H : Finset (Axes T I)} {E : Fin k → Event (Axes T I) K}

theorem fixed_value (w : Unroll.Path P U s) (d : P.mate i = i) (h : ℕ) (t : h ≤ k) :
    (w.x h).q i = (w.x 0).q i := by
  induction h with
  | zero => rfl
  | succ h ih =>
    let a : Fin k := ⟨h,t⟩
    have e : i ∉ (s a).scope := fun x => (w.step a).ordinary _ x d
    exact ((w.step a).price i).trans ((if_neg e).trans (ih (by omega)))

theorem pair_value (w : Unroll.Path P U s) (d : P.mate i ≠ i) :
    (w.x 0).q i + (w.x 0).q (P.mate i) = P.pay i + P.pay (P.mate i) := by
  have t := (w.valid 0).real i
  generalize e : (w.x 0).nodes ((w.x 0).m i) = f at t
  cases t with
  | point b =>
    have h := (b.singleton i).mp rfl
    exact (d ((congrArg _ h).trans (b.fixed.trans h.symm))).elim
  | pair b =>
    rcases (b.two i).mp rfl with h|h
    · rw [h]; exact b.amount
    rw [h,b.returnTo,add_comm,add_comm (P.pay _)]
    exact b.amount
  | fork => exact (w.bottom i _ _ _ _ e).elim

theorem input_fee (w : Unroll.Path (plant S) D E) (t : Finset T) (d : Finset I) :
    ∑ i ∈ axes t d, (w.x 0).q i = Arbor.residual S (w.x k).q t d := by
  have p (i : I) : (w.x 0).q (inr (inl i)) + (w.x 0).q (inr (inr i)) =
      2 * S.fee i := by
    rw [two_mul]
    exact pair_value w (i:=inr (inl i)) (by simp [plant,mate])
  have g (x : T) : (w.x k).q (inl x) = (w.x 0).q (inl x) :=
    fixed_value w rfl _ le_rfl
  rw [axes,sum_disjSum,sum_disjSum,← sum_add_distrib,Arbor.residual]
  simp only [p,g,← mul_sum,add_comm]

theorem initial_fee (w : Unroll.Path (plant S) D E) (v : S.tight t d)
    (h : Matched S (w.x k).q) : ∑ i ∈ axes t d, (w.x 0).q i = 0 := by
  rw [input_fee,h.gap v.1.1,v.2,mul_zero]

theorem switched_fee (w : Unroll.Path (plant (S.forward B t d a₀)) D E)
    (v : S.Step t d B) (h : ∀ x ∈ t, (w.x k).q (inl x) = 2*S.price x) :
    ∑ i ∈ axes t d, (w.x 0).q i = 2 * (a₀:ℤ) * d.card := by
  rw [input_fee,Arbor.residual,sum_congr rfl h,← mul_sum]
  have f := v.chosen.2
  have e : (∑ i ∈ d, (S.forward B t d a₀).fee i) =
      (∑ i ∈ d, (-S.fee i + (a₀:ℤ))) := by
    refine sum_congr rfl fun i b => ?_
    simp [Chart.forward,LDMI.change,b]
  rw [e,sum_add_distrib,sum_neg_distrib,sum_const,nsmul_eq_mul]
  rw [Chart.gap] at f
  rw [sub_eq_zero.mp f]
  ring


end
end FastLDMI.Crossing
