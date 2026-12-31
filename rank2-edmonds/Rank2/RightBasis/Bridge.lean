import Rank2.RightBasis.Length
import Rank2.RightBasis.Speed

/-! If there are more variables than matrix entries, the ordered basis
reduces the numerical problem to a single fixed smaller shape. -/
set_option autoImplicit false
namespace Rank2.RightBasis
open Pencil Run UniformMM Polynomial Synth
variable {n p m b w C : ℕ} {full : Bool} {D s : ℝ} {B : UniformMM.Config}
  {K : Type} [Field K] [DecidableEq K] {a : Data n p m K} {g : Gauge K}

abbrev Runner (n p : ℕ) (K : Type) :=
  ∀ d : ℕ, Data n p d K → Run (ℕ × Support d)

def size (n p m : ℕ) := min m (n*p)

def run (B : UniformMM.Config) (h : K → ℕ) (a : Data n p m K) (q : Runner n p K) :
    Run (ℕ × Support m) :=
  (Run.step () 12).bind fun _ =>
    if m ≤ n*p then q m a else
      (batches B h a).bind (finish (q (n*p)) h a)

noncomputable def charge (D s : ℝ) (m d : ℕ) :=
  ⌊scale D s * ((m+(d+1):ℕ):ℝ) * ((d+1:ℕ):ℝ)^(s-1)⌋₊

noncomputable def overhead (D s : ℝ) (n p m : ℕ) :=
  let d := size n p m
  17 + extra n p m d + charge D s m d

omit [DecidableEq K] in
theorem expand {r : Run (ℕ × Support m)} {t : ℕ} (h : Answers full a r w) :
    Answers full a ((Run.step () t).bind fun _ => r) (t+w) :=
  ⟨h.1,Nat.add_le_add_left h.2.1 t,h.2.2⟩

omit [DecidableEq K] in
theorem lift_cost {r : Run (ℕ × Support m)} {w' : ℕ} (h : Answers full a r w)
    (hw : w ≤ w') : Answers full a r w' :=
  ⟨h.1,h.2.1.trans hw,h.2.2⟩


set_option maxHeartbeats 600000 in
theorem run_ok (hmm : UniformMM.Solves B C 1 1 1 s) (he : UniformElim.Solves B C D s)
    (hD : 0 < D) (hs : 2 ≤ s) (ha : InputBound g b a) (q : Runner n p K)
    (hq : ∀ x, Answers full x (q (size n p m) x) w) :
    Answers full a (run B (height g) a q) (w+overhead D s n p m) := by
  by_cases h : m ≤ n*p
  · rw [size,min_eq_left h] at hq
    simp only [run,ite_eq_left h]
    exact lift_cost (expand (hq a)) (by dsimp only [overhead];omega)
  rw [size,min_eq_right (le_of_not_ge h)] at hq
  let r := batches B (height g) a
  obtain ⟨hu,_,l,hl,hw⟩ := batches_ok hmm he hs ha
  have hf := finish_ok (q:=q (n*p)) (g:=g) hu hu.size (hq _)
  have ht : l*blockFee D s n p ≤ charge D s m (n*p) := by
    have hx := total_bound hD hs hl
    rw [Nat.cast_add,Nat.cast_ofNat] at hx
    exact Nat.le_floor ((add_le_add_iff_right _).mp hx)
  have hw' : r.work ≤ charge D s m (n*p) + 5 :=
    hw.trans (Nat.add_le_add_right ht _)
  simp only [run,ite_eq_right h]
  have hz : Answers full a (r.bind (finish (q (n*p)) (height g) a))
      (r.work+(w+extra n p m (n*p))) :=
    ⟨hf.1,Nat.add_le_add_left hf.2.1 r.work,hf.2.2⟩
  refine lift_cost (expand hz) ?_
  simp only [overhead,size,min_eq_right (le_of_not_ge h)]
  omega

end Rank2.RightBasis

