import NR15.Root.Carrier

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Carrier
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
open Vault Wires
variable {X F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {l m n j k a : ℕ} {s : Stack} {T : Finset ℕ}
    {A B : Mem F} {y : Wires.Result F} {v : Wires.Schedule F}

def bulk (y : Wires.Result F) := (complete y).1.1 + len y
def light (y : Wires.Result F) := (restricted y).1.1 + (black y).1

abbrev Arg (F : Type) := ((ℕ × ℕ) × Stack) × Schedule F × Mem F × Mem F

theorem quick_deploy :
    Quick F (fun x : Arg F => x.2.1.1.1+x.1.2.1)
      (fun x => deploy x.1.1.1 x.1.1.2 x.1.2 x.2.1 x.2.2.1 x.2.2.2) := by
  have p : Quick F (fun x : Arg F => x.2.1.1.1+x.1.2.1)
      (fun x => evaluate x.2.1.1 x.2.2.1) :=
    (show Fixed F (fun x : Arg F => (x.2.1.1,x.2.2.1)) by circuit).paid _ (Quick.unit _) |>.seq
      (paid_evaluate (a:=fun x : Arg F => (x.2.1.1,x.2.2.1)) (Quick.unit _) fun _ => by
        push_cast; linarith)
  let f (z : Arg F × Mem F) :=
    install z.1.1.1.1 z.1.1.1.2 z.1.1.2 z.1.2.1.2 z.2 z.1.2.2.2 z.1.1.2.1
  apply Quick.step (g:=f) p
  let h (z : ((Arg F × Mem F) × ℕ) × Mem F) :=
    store z.2 (addr z.1.1.1.1.1.1 z.1.1.1.1.1.2 (z.1.1.1.1.2.2 z.1.2))
      (z.1.1.2 (z.1.1.1.2.1.2 (z.1.1.1.1.2.2 z.1.2)))
  exact payScan (show Fixed F (fun z : Arg F × Mem F => z.1.1.2.1) by circuit)
    (by circuit) (show Fixed F h by unfold h; circuit) (Quick.unit _) fun _ => by
      push_cast; linarith

abbrev Pack (F : Type) := Wires.Result F × ℕ × Mem F × Mem F

theorem quick_large :
    Quick F (fun x : Pack F => bulk x.1)
      (fun x => large x.1 x.2.1 x.2.2.1 x.2.2.2) :=
  by
  have p : Quick F (fun x : Pack F => len x.1)
      (fun x => tab 0 (len x.1) (fun i => i)) :=
    Index.tabQuick (by circuit) (by circuit)
      (show Fixed F (fun x : Pack F × ℕ => x.2) by circuit)
  have q : Quick F (fun x : Pack F => bulk x.1)
      (fun x => tab 0 (len x.1) (fun i => i)) :=
    Paid.mono p (by intro x; simp [bulk])
  have d : Quick F (fun x : Pack F => bulk x.1) (fun x =>
      (((x.2.1,len x.1),entire (len x.1)),complete x.1,x.2.2.1,x.2.2.2)) :=
    ((Quick.fixed _ Fixed.var).pair q).thenFixed
      (show Fixed F (fun z : Pack F × Mem ℕ =>
        (((z.1.2.1,len z.1.1),(len z.1.1,z.2)),complete z.1.1,z.1.2.2.1,z.1.2.2.2)) by circuit)
  exact d.seq quick_deploy (fun _ => rfl)

theorem quick_small :
    Quick F (fun x : Pack F => light x.1)
      (fun x => small x.1 x.2.1 x.2.2.1 x.2.2.2) :=
  Quick.bind _ (show Fixed F (fun x : Pack F =>
    (((x.2.1,len x.1),black x.1),restricted x.1,x.2.2.1,x.2.2.2)) by circuit)
    quick_deploy (fun _ => rfl)

end NR15.Root.Carrier
