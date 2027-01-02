import NR15.Flag.StaticMass

/-! Prepare the actual restricted table. Copying all local choices
costs the width times the number of targets. The sparse external
probe grids are only accessed by their handles. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Static
open NR53 NR15.Run Finset Dyad
variable {F : Type} [Field F] [DecidableEq F]
    {m n i j k l t L c p a b o w h r : ℕ}
    {δ : ℝ} {ι D : Type*} {T : ι → ℝ}


variable {x : Book F} {z : Page F}

def setup (z : Page F) (y : Ids) : ℝ :=
  ((z.2.1:ℝ)+1)*(y.1+1:ℝ)

theorem paid_panel (a : ι → Page F × Ids) :
    Paid F a (fun i => panel (a i).1 (a i).2)
      (fun i => setup (a i).1 (a i).2) := by
  let T := fun i => setup (a i).1 (a i).2
  let U := fun i => ((a i).2.1:ℝ)+1
  let n := fun i => (a i).1.2.1
  have u : Budget U := fun i => by simp [U]
  have b : Budget T := fun i => one_le_mul_of_one_le_of_one_le (by simp) (u i)
  have g : ∀ i, (n i:ℝ)*U i ≤ T i :=
    fun i => mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (u.nonneg i)
  have l : ∀ i, (n i:ℝ) ≤ T i := fun i =>
    (le_mul_of_one_le_right (by positivity) (u i)).trans (g i)
  have p := Paid.input (F:=F) (a:=a) (T:=T)
  have q := Fixed.var (F:=F) (X:=Page F × Ids)
  let f := fun (i : ι) (t j : ℕ) => choice (a i).1.1 (point (a i).1 t) ((a i).2.2 j)
  have v : Paid F a (fun i => tab (fun _ => (0,0)) (n i)
        (fun t => tab (0,0) (a i).2.1 (f i t))) T := by
    refine Paid.tabulate (f:=fun i t => tab (0,0) (a i).2.1 (f i t)) b u 1
      (by simpa using g) p.fst.snd.fst (((Fixed.num 0).pair (.lit 0)).empty.paid _ b) ?_
    let y := fun j : Tick n => (a j.1,j.2.val)
    let c := fun x : ((Page F × Ids) × ℕ) × ℕ =>
      choice x.1.1.1.1 (point x.1.1.1 x.1.2) (x.1.1.2.2 x.2)
    exact Fixed.var.fst.snd.fst.payTab ((Fixed.num 0).pair (.lit 0))
      (show Fixed F c by unfold c; circuit) y (fun j => u _)
      (fun j => le_add_of_nonneg_right zero_le_one)
  let v₀ := fun x : (Page F × Ids) × ℕ => (record x.1.1.1 (point x.1.1 x.2)).2
  exact (p.snd.fst.pair (p.fst.fst.snd.fst.fst.pair p.fst.snd.fst)).pair
    (v.pair ((q.fst.snd.fst.payTab (Fixed.lit 0).empty.empty
      (show Fixed F v₀ by unfold v₀; circuit) a b l).pair p.fst.fst.snd.fst.snd))

end NR15.Flag.Static
