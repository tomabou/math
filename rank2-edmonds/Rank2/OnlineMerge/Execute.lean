import Rank2.OnlineMerge.Tree

/-! Online execution of the two recursive calls and the recentering
between them. The multipliers are independent of the depth. -/
set_option autoImplicit false
namespace Rank2.OnlineMerge
open Online Merge Fast OnlineFast
variable {d t s n l k c u r M : ℕ} {B : UniformMM.Config}

abbrev RunPart (p : Part d t n c u r) :=
  ∀ s hs, EC (p s hs) 4096 8

def blankEC (d t s c u r : ℕ) : EC (blank d t s c u r) 4096 6 :=
  (EC.tab (I:=Fin s) (c:=4096) (A:=Input d t s c u r)
    (fun _ => EC.lit false (by decide)) (by apply of_decide_eq_true;rfl)).up
    (by apply of_decide_eq_true;rfl)

def unitEC (T : Template c) (hk : 2 ≤ k) (d t u r : ℕ) :
    RunPart (unit k d t c u r) := fun s hs => by
  unfold unit
  refine EC.control (EC.branchD (a:=6) (b:=6) ?_ ?_)
  · intro h
    apply OnlineMerge.castEC
    exact (leafEC T hk d t u r).absorb (d:=3582) (leaf_read k d t c u r) (by decide)
  · intro _
    exact blankEC d t s c u r

@[macro_inline] def branchEC {p : Part d t n c u r} (B : UniformMM.Config) (M : ℕ)
    (e : Unit → RunPart p) : RunPart (branch B M p) := fun s hs => by
  unfold branch
  by_cases h : s=0
  · rw [ite_eq_left h]
    exact (blankEC d t s c u r).control.control
  · rw [ite_eq_right h]
    let j := min n s
    let i := s-j
    have he : j+i=s := by unfold i j;omega
    exact (OnlineMerge.castEC he (forkEC B ((1+c)*(2*n)) M (by omega : 0<j+i)
      (e () j (min_le_left ..)) (e () i (by unfold i j;omega)))).control.control

def treeEC (T : Template c) (B : UniformMM.Config) (hk : 2 ≤ k) (d t u r M : ℕ) :
    ∀ n hn, RunPart (tree B k d t c u r M n hn) :=
  bisect (R:=fun n hn => RunPart (tree B k d t c u r M n hn))
    (fun _ => by rw [tree,bisect_one];exact unitEC T hk d t u r)
    (fun i hi ih => by
      rw [tree,bisect_two _ _ hi]
      exact branchEC B M ih)

end Rank2.OnlineMerge
