import NR15.Flag.VaultPay

/-! Expand the output tag for each nonpivot arm at the
budgeted depth. Pivot slots always carry the empty list. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Bottom.Pass.Vault
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR53.Skew NR15.Run Finset Numerical Module
open NR15.Tier
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {ι : Type*} {T : ι → ℝ} {N R : ℕ}



open Course Sight
variable {δ : ℝ} {u : Bool}

variable {i j k h l t : ℕ}

abbrev Pull := TagTree.Array × Entry × ℕ

theorem paid_ids {a : ι → Pull} (b : Budget T)
    (w : ∀ i, ((a i).2.2:ℝ) ≤ T i) :
    Paid F a (fun i => ids (a i).1 (a i).2.1 (a i).2.2) T := by
  have f : Fixed F (fun z : Pull => (z.1,z.2.1.2.2,z.2.2)) := by circuit
  have u := (f.paid a b).seq (TagTree.paid b w)
  exact (Paid.input.pair u).thenFixed (show Fixed F (fun z : Pull × Ids =>
    if z.1.2.1.1 = 0 then (0,fun _ => 0) else z.2) by circuit) b

abbrev Addr (F : Type) := (Shelf F × ℕ × ℕ) × Index
def entryAt (x : Addr F) := note x.1.1.1 x.2
def ranks (x : Addr F) := tab 0 x.1.2.1 (fun i => (entryAt x i).1)
def costs (x : Addr F) := tab 0 x.1.2.1 (fun i => (entryAt x i).2.1)
def find (x : Addr F) (i : ℕ) : Pull :=
  (x.1.1.2.2.1.1.2,entryAt x i,x.1.2.2)
def expose (x : Addr F) := tab (0,fun _ => 0) x.1.2.1
  (fun i => ids x.1.1.2.2.1.1.2 (entryAt x i) x.1.2.2)

theorem paid_expose {a : ι → Addr F} (b : Budget T)
    (w : ∀ i, ((a i).1.2.1:ℝ)*((a i).1.2.2+1:ℝ) ≤ T i) :
    Paid F a (expose ∘ a) T := by
  let n := fun i => (a i).1.2.1
  let U := fun i => ((a i).1.2.2:ℝ)+1
  have u : Budget U := fun _ => le_add_of_nonneg_left (by positivity)
  have e : Fixed F (fun _ : Addr F => ((0,fun _ => 0) : Ids)) := by circuit
  refine Paid.tabulate (n:=n) (f:=fun i j =>
    ids (a i).1.1.2.2.1.1.2 (entryAt (a i) j) (a i).1.2.2) b u 1 (by simpa using w)
    (Fixed.var.fst.snd.fst.paid a b) (e.paid a b) ?_
  have f : Fixed F (fun z : Addr F × ℕ => find z.1 z.2) := by
    unfold find entryAt note; circuit
  have q : Budget (fun j : Tick n => U j.1) := fun _ => u _
  exact (f.paid _ q).seq (paid_ids q (fun _ => le_add_of_nonneg_right zero_le_one))

end NR15.Flag.Ordered.Bottom.Pass.Vault
