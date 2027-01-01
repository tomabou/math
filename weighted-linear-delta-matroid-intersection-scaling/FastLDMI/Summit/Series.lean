import FastLDMI.Summit.Plan

open Matrix Finset LDMI LDMI.Check Sum
open scoped Matrix symmDiff
namespace FastLDMI.Summit
open Polar Arbor Global Global.Marked Pulse
noncomputable section
variable {T I K : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I] [Field K]
    {A : Mat (Axes T I) K} {y : Numeric.Face T I K} {F Q : Chart T I K}
    {X Y Z : Store (Axes T I) K} {L J G H : Square T I K}
    {N M u R τ β fee n : ℕ} {kern : MM.Kernels} {v : Axis (Axes T I)}
    {t : Finset T} {d : Finset I}
    {ε b c : ℝ} {m i : ℕ} {data : Label m i}
variable [DecidableEq K]
variable {S₁ S₂ : ℝ}


theorem inflated (q : Arithmetic ε) :
    Series (funds q) ε := by
  have h {b : ℝ} (e : 0 ≤ b) : Series (fun n : ℕ => ⌈b*(↑(4*n:ℕ):ℝ)^ε⌉₊) ε := by
    have a := Series.ceiling (a:=b*4^ε) (by positivity) q.valid.positive.le
    apply a.mono
    intro n _
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num) (by positivity),mul_assoc]
  exact (((h q.valid.wide.pos.le).initial 1).together (h q.valid.thin.pos.le)).together q.exchange_ok

theorem tariff_series (q : Arithmetic ε) :
    Series (fun n => Fir.tariff (funds q n) (largeLimit n)) ε := by
  have w := (((inflated q).factor 100000).right Series.logLimit).right Series.logLimit
  have j := ((Series.logLimit.constant 1).right (Series.fixed 200)).left (w.factor 20)
  exact j.factor 200000

theorem rate_series (q : Arithmetic ε) :
    Series (fun n => chargeRate (funds q n) (largeLimit n)) ε := by
  have e := Series.logLimit.constant 1
  have w := ((tariff_series q).factor 2000).right (e.logPow 2)
  have g := ((inflated q).factor 640000).right (e.logPow 3)
  exact ((g.together w).constant 100).factor 8

def positive : Global.Marked.Positive :=
  fun kern _ _ _ m i N _ data h =>
    handler kern (both m i) data.M (largeLimit N) h.size.pos

theorem valid : positive.Valid := by
  intro ε q
  refine ⟨_,_,rate_series q,(tariff_series q).factor 4,?_⟩
  intro K _ _ m i N u data h
  exact ⟨_,le_rfl,handles (plan q K h) (scale q h.size) h.size (costed q h.size)⟩


end
end FastLDMI.Summit
