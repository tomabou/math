import WLMI.ThreadBits.FitTree
import WLMI.ThreadBits.FitMeasure
import WLMI.ThreadBits.ProposeDense
import WLMI.ThreadBits.StartFee

/-! # A polynomial scalar allowance for every generated fitter on arbitrary inputs -/
noncomputable section
namespace WLMI.ThreadBits.Fitting
open WLMI.History WLMI.Model WLMI.WeightBits
open WLMI.Twin (tree Value)
open WLMI.PivotBits.TraceCheck (plain cat fork choose)
variable {K X : Type} [Field K] [DecidableEq K] {C : Machine K}
  {n m b c j i k t u s a d J : ℕ} {x y : V} {A B : Twin.Tree}

open WLMI.Flag

theorem compiled {g : Ball.Graph (n+n) n → Wt n → Ball.Result (n+n)}
    (B : Build K (fun z : Ball.Graph (n+n) n × Wt n => g z.1 z.2) t)
    (hg : ∀ G w, Ball.Quantile G w b J (g G w))
    (ha : 10000*(n+1)^2+t ≤ graphTime n b J)
    (h : ∀ x, C.safe k (tree B.program) x) :
    FitsCode C k (Flag.compileFit B hg ha) := by
  intro x
  apply C.seq (C.free rfl)
  apply C.seq _ (C.free rfl)
  apply C.pair (C.free rfl)
  exact C.seq (C.free rfl) (h _)

def fee (i : ℕ) := 16*i*i+100*i+400

theorem fee_poly : Poly fee := by
  unfold fee
  poly_bound

theorem fitter_safe (L : Laws C) (R : FitLaws C)
    (hn : 0<n) (hb : b ≤ 2*n) (hj : n+n+n ≤ 2^J) (hp : 0<J)
    (hn' : n ≤ i) (hj' : J ≤ i) : FitsCode C (fee i) (Flag.fitter hn hb hj hp) := by
  have hen := engines L R J (by omega : 0<n+n) hn (by omega) (by omega)
    (by unfold Ball.fuel fee; omega : 2*Ball.fuel (n+n) n ≤ fee i)
  have hsize : n+1 ≤ 2*n := by omega
  have hh := Nat.pow_le_pow_left hsize 2
  by_cases ht : b = 0
  · subst b
    let P : Ball.Engine K (n+n) n J := Ball.engine J (by omega) hn (by omega) (by omega)
    refine compiled (g:=Ball.tree P ⟨0,hn⟩) (Ball.treeCode P ⟨0,hn⟩)
      (fun _ _ => Ball.tree_ok P _) ?_ (spanning L hen _ (by unfold fee; omega))
    have ht := Nat.mul_le_mul hsize hsize
    have hx := Nat.mul_le_mul (show n+n+n+1 ≤ 4*n by omega)
      (Nat.le_self_pow (by decide : 2 ≠ 0) (J+1))
    have hh' := Nat.mul_le_mul (show n+n+1 ≤ 3*n by omega) hsize
    unfold graphTime
    ring_nf at ht hx hh' hh ⊢
    omega
  · have hs : Ball.Sizes (n+n) n b J := ⟨hn,by omega,by omega,hj,hp⟩
    let F : Ball.Device K (n+n) n b J := Ball.device (by omega) hs
    unfold Flag.fitter
    dsimp only
    rw [dite_eq_right ht]
    refine compiled (g:=F.out) F.code F.spec ?_ ?_
    have hs' : Ball.iterations b J ≤ 16*i*i :=
      Nat.mul_le_mul (show 8*b ≤ 16*i by omega) hj'
    exact quantile L R hen (Buffers.balanced J hn (by omega)) ⟨0,hn⟩
      (Nat.mul_pos (Nat.mul_pos (by decide) hs.budget) hs.room : 0 < Ball.iterations b J)
      (by unfold fee; omega)


theorem fitters (L : Laws C) (R : FitLaws C) (hJ : J ≤ i) (h : fee i ≤ j) :
    ∀ {n b} (hn : 0 < n) (hb : b ≤ 2*n) (hj : n+n+n ≤ 2^J) (hp : 0 < J),
      n ≤ i → FitsCode C j (Flag.fitter hn hb hj hp) :=
  fun {_ _} hn hb hj hp hi x => C.mono (fitter_safe L R hn hb hj hp hi hJ x) h

end WLMI.ThreadBits.Fitting
