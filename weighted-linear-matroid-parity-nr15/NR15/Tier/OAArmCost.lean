import NR15.Tier.OAArm
/-! The second-kind branch uses no saturated calls. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.OA
open NR53 NR53.Skew Matrix Finset NR15.Root.Schur
open NR15.Root.Flag NR15.Root.DNS NR15.Root.DNS.Spine
open scoped Classical
variable {F I : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I} {ρ ι κ : I → ℕ}
  {S T Q U X Y Z : Finset I} {f c g x y : I → F} {i j : I}
  {A B C : Sequence I F} {v : Note I F}

open NR15.Run RangeCheck
open NR15.Root.Flag.Wires (Result Mono)
variable {e : I → ℕ} {χ : I → Bool} {m n q : ℕ}

open NR15.Flag.Ordered.TF (emitted)
variable {r : Local F} {P R : Routes I} {w : Sequence S F}

variable {Z₀ t : ℝ} {a : Input F} {z : State} {u : Label F} {γ : Service F}

def byArm (x : Step F) (b : Index) : Tx F :=
  let i := x.1.2.2.2.1
  (x.1.1,x.2,unit F i b.2 (shade x.1.1.1.1.1 i),(x.2.2 b.2).2)
def Second : Row (Step F) State := fun x y t =>
  1 ≤ t ∧ (x.1.2.1.1:ℝ) ≤ t ∧
    if (findArm x).1 then Deliver (byArm x (findArm x)) y t else y = x.2

theorem pay_arm {J : Type} {a : J → Step F} {t : J → ℝ}
    (u : Budget t) (b : ∀ i, ((a i).1.2.1.1:ℝ) ≤ t i) :
    Paid F a (fun i => findArm (a i)) t := by
  let v := fun z : (Step F × ℕ) × Index =>
    let x := z.1.1
    let k := x.1.2.1.2 z.1.2
    take (eligible x k) x.1.1.1.2.1 z.2 k
  exact payScan (show Fixed F (fun x : Step F => x.1.2.1.1) by circuit)
    (show Fixed F (fun _ : Step F => ((false,0) : Index)) by circuit)
    (show Fixed F v by unfold v; circuit) u b

theorem pay_second : Bill F (Second (F:=F)) := by
  apply Bill.uniform
  intro J x y t h
  have u : Budget t := fun i => (h i).1
  have d := pay_arm (a:=x) u (fun i => (h i).2.1)
  apply Paid.split u (d.thenFixed Fixed.var.fst u)
  · let q := fun z : Step F × Index => byArm z.1 z.2
    have v := (Paid.input.pair d).thenFixed (show Fixed F q by unfold q; circuit) u
    obtain ⟨p,C,l⟩ := v
    let J₀ := {i // (findArm (x i)).1 = true}
    have r : Paid F (fun i : J₀ => x i.val) (fun i => q (x i.val,findArm (x i.val))) (fun i => t i.val) := ⟨p,C,fun i => l i.val⟩
    refine r.seq (pay_deliver.paid ?_)
    intro i
    have w := (h i.val).2.2
    rwa [ite_eq_left i.property] at w
  let J₀ := {i // (findArm (x i)).1 ≠ true}
  refine (Fixed.var.snd.paid (fun i : J₀ => x i.val) (fun i => u i.val)).congr ?_
  intro i
  have w := (h i.val).2.2
  rwa [ite_eq_right i.property,eq_comm] at w

end NR15.Tier.OA
