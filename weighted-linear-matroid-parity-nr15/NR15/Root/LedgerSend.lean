import NR15.Root.LedgerTouch

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Ledger
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
open Hall Vault
variable {X Y F : Type} [Field F] [DecidableEq F]

abbrev Link (F : Type) := Faces × Round F

theorem quick_touch :
    Quick F (fun x : (Faces × Stack) × Mem F => x.1.2.1) (fun x => touch x.1.1 x.1.2 x.2) := by
  let r (x : (Faces × Stack) × Mem F) (i : ℕ) :=
    (true,x.1.1.2.2 (x.1.2.2 i),x.2 (x.1.2.2 i+1))
  exact Board.quick_paint (f:=r)
    (show Fixed F (fun x : (Faces × Stack) × Mem F => x.1.2.1) by circuit)
    (show Fixed F (fun _ : (Faces × Stack) × Mem F => fun _ : ℕ => (0:F)) by circuit)
    (by unfold r; circuit)

def thin (x : Link F) := x.2.1.1.1+x.2.2.1

theorem quick_offer : Quick F (fun x : Link F × ℕ => thin x.1)
    (fun x => offer x.1.1 x.1.2.2 x.1.2.1.1 x.1.2.1.2.1 x.1.2.1.2.2 x.2) := by
  let f (x : Link F × ℕ) (i : ℕ) := x.1.2.1.2.2.2.1 (x.1.1.2.1 x.2) i
  have p := quick_sum (f:=f)
    (show Fixed F (fun x : Link F × ℕ => x.1.2.1.1) by circuit)
    (show Fixed F (fun x : Link F × ℕ => x.1.2.1.2.1) by circuit)
    (by unfold f; circuit)

  let b := fun x : Link F × ℕ => thin x.1
  have t := (Quick.fixed b (show Fixed F (fun x : Link F × ℕ => (x.1.1,x.1.2.2)) by circuit)).pair
    (p.enlarge (fun _ => Nat.le_add_right ..))
  have v := t.after quick_touch (fun _ => Nat.le_add_left ..)
  exact ((Quick.fixed b (show Fixed F (fun x : Link F × ℕ => x.1.1.1 x.2) by circuit)).pair v).thenFixed
    (show Fixed F (fun x : Bool × Mem F => if x.1 then x.2 else fun _ => 0) by circuit)

def send (x : Link F × ℕ) :=
  write x.1.1 x.1.2.2 x.1.2.1.1 x.1.2.1.2.1 x.1.2.1.2.2 x.2

def charge (x : Link F × ℕ) := x.2*(thin x.1+1)

theorem quick_send : Quick F charge (send (F:=F)) := by
  let f (x : Link F × ℕ) := offer x.1.1 x.1.2.2 x.1.2.1.1 x.1.2.1.2.1 x.1.2.1.2.2
  exact table (b:=charge) (r:=f) (d:=fun x => thin x.1)
    (show Fixed F (fun x : Link F × ℕ => x.2) by circuit)
    (show Fixed F (fun _ : Link F × ℕ => fun _ : ℕ => (0:F)) by circuit)
    (quick_offer.compose (show Fixed F (fun x : (Link F × ℕ) × ℕ => (x.1.1,x.2)) by circuit))
    (fun _ => le_rfl)

end NR15.Root.Ledger
