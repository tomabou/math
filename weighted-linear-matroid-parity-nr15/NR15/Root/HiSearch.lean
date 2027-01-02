import NR15.Root.HiCharge

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 Finset
open scoped Classical

namespace Search
open NR15.Run
variable {X F : Type} [Field F] [DecidableEq F] {G : Graph X} {I : Type*}
  {x : I → X} {T : I → ℝ}

def work (G : Graph X) (x : X) := (2*G.n x + 2 + ∑ i ∈ range (G.n x), (G.deg x i + 1)) * width G x

theorem pending_le (G : Graph X) (x : X) (v : ℕ → ℕ) (s : State) :
    pending G x v s ≤ ∑ i ∈ range (G.n x),v i :=
  sum_le_sum fun i _ => by split <;> omega

theorem Graph.Fast.solve (f : G.Fast F) (ok : ∀ i, G.OK (x i))
    (l : ∀ i, (work G (x i):ℝ) ≤ T i) :
    ∃ y, (∀ i, Optimal G (x i) (y i)) ∧ Paid F x y T := by
  choose y k c a b d e h using fun i => (valid G (x i)).finish (ok i)
  have m (i : I) : (2*(G.n (x i)):ℝ) + 2 ≤ T i := by
    apply le_trans _ (l i)
    unfold work
    push_cast
    exact le_trans (le_add_of_nonneg_right (by positivity)) 
      (le_mul_of_one_le_right (by positivity) (width_pos ..))
  have q := f.paid_start (a:=x) (T:=T)
    (fun i => by linarith [m i,Nat.cast_nonneg (α:=ℝ) (G.n (x i))])
    (fun i => by linarith [m i])
  have p : Paid F (fun i => start G (x i)) (fun i => (x i,encode G (x i) (y i))) T := by
    apply f.bill.loop (test:=active) (by circuit) on a (fuel:=fun i => G.n (x i))
    · intro i
      exact (d i).trans (by simpa using pending_le G (x i) (fun _ => 1) (init G (x i)))
    · intro i
      simp [active,encode,show Tournament.tree (G.n (x i)) (y i).2 1 = 0 from b i]
    · intro i
      apply le_trans _ (l i)
      have u := (e i).trans (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (pending_le ..)) (Nat.cast_nonneg _))
      unfold work
      push_cast
      push_cast at u
      nlinarith [width_pos G (x i)]
    · exact (Fixed.left.seq f.size).paid _
        (fun i => by linarith [m i,Nat.cast_nonneg (α:=ℝ) (G.n (x i))])
  exact ⟨fun i => (y i).1,fun i => (h i).complete (b i),(q.seq p).snd.fst⟩

end Search
end NR15.Root.High
