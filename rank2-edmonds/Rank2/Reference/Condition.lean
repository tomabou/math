import Rank2.Reference.Compute

/-! Short-circuit compilation. An equation costs two scalar computations,
a subtraction (here built from negation and addition), a test and a jump. -/
set_option autoImplicit false
namespace Rank2.Reference
open Synth Run

variable {n p m L w : ℕ} {K : Type} [Field K] [DecidableEq K]
  {a : Data n p m K} {h : K → ℕ}

def difference (u v : Tm) := u.add v.neg

def test : Fml → Solver n p m → Solver n p m → Solver n p m
  | .eq u v, yes, no =>
    .cond (.isZero (scalar n p m (difference u v))) yes no
  | .yes, yes, _ => yes
  | .no, _, no => no
  | .and f g, yes, no => test f (test g yes no) no
  | .or f g, yes, no => test f yes (test g yes no)
  | .not f, yes, no => test f no yes

def price : Fml → ℕ
  | .eq u v => cost (difference u v)+2
  | .and f g | .or f g => price f + price g
  | .not f => price f
  | _ => 0

theorem test_simple (f : Fml) {u v : Solver n p m}
    (hu : Normal.Simple (2+n+p+m) u) (hv : Normal.Simple (2+n+p+m) v) :
    Normal.Simple (2+n+p+m) (test f u v) := by
  induction f generalizing u v with
  | eq => exact .test (elementary _) hu hv
  | yes => exact hu
  | no => exact hv
  | and _ _ hf hg => exact hf (hg hu hv) hv
  | or _ _ hf hg => exact hf hu (hg hu hv)
  | not _ hf => exact hf hv hu

theorem equate (hs : Charge a h L) (u v : Tm) :
    Meets ((scalar n p m (difference u v)).isZero.run h a)
      (theory (entriesOf a 0) u v) (cost (difference u v)+1) (L*cost (difference u v)+2) := by
  obtain ⟨he,hw,hp⟩ := scalar_ok hs (difference u v)
  simp only [Meets, Code.run, bind_val, bind_work, bind_peak, Run.step, he, Nat.max_zero]
  refine ⟨?_,Nat.add_le_add_right hw _,hp⟩
  simp only [theory,difference,Tm.eval,← sub_eq_add_neg,sub_eq_zero]

abbrev Paid (h : K → ℕ) (a : Data n p m K) (L : ℕ) (q : Solver n p m)
    (y : ℕ × Support m) (w : ℕ) := Meets (q.run h a) y w (L*w+2)

theorem relax {q : Solver n p m} {y : ℕ × Support m} {w' : ℕ}
    (hq : Paid h a L q y w) (hw : w ≤ w') : Paid h a L q y w' :=
  hq.weaken hw (mono _ hw)

end Rank2.Reference
