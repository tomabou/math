import NR15.Root.ForJob

/-! A nonuniform inner loop under a uniform program. The per-item
lengths appear only in the time proof and not on the input tape. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Numerical
open NR53 NR15.Run NR15.Root.Index Finset
variable {F X Y : Type} [Field F] [DecidableEq F]
    {ι : Type} {a : ι → X} {T : ι → ℝ}

def inner (g : (X × ℕ) × Y → Y) (s : X → Y) (x : X) :=
  scan (s x) (fun k y => g ((x,k),y))

theorem priced_inner {n : X → ℕ} {d : X × ℕ → ℕ} {s : X → Y} {g : (X × ℕ) × Y → Y}
    (fn : Fixed F n) (fs : Fixed F s) (p : Quick F (fun z => d z.1) g)
    (t : Budget T)
    (h : ∀ i, ((∑ k ∈ range (n (a i)), (d (a i,k)+1):ℕ):ℝ) ≤ T i) :
    Paid F a (fun i => inner g s (a i) (n (a i))) T := by
  let J := Job.fast _ _ p
  let c := fun x k => ∑ j ∈ range k, (d (x,j)+1)
  have u (x : X) (k : ℕ) : Job.Trace J x (s x) k (inner g s x k) (c x k+1) := by
    induction k with
    | zero =>
      have e : c x 0 = 0 := by simp [c]
      rw [e]
      exact .nil
    | succ k ih =>
      have e : c x (k+1)+1 = c x k + 1 + (d (x,k)+1) := by
        unfold c
        rw [sum_range_succ]
        omega
      rw [e]
      exact .push ih ⟨rfl,le_rfl⟩
  let S := fun i => 2*T i
  have v : Budget S := fun i => by unfold S; linarith [t i]
  have y := ((Fixed.var.pair fn).pair fs).paid a v
  apply Paid.grow (k:=2) (T:=S) _ (by simp [S])
  exact y.seq ((Job.cycle J).pay.paid fun i => ⟨_,(u (a i) _).run,by
    rw [Nat.cast_add,Nat.cast_one]
    unfold S c
    linarith [h i,t i]⟩)

end NR15.Flag.Numerical

