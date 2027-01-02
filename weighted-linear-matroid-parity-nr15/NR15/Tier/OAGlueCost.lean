import NR15.Tier.OAGlue
/-! Bill the reverse-order label buffer using a per-label loop. -/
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

abbrev Aug (F : Type) := Output × Stack × Local F
abbrev AugStep (F : Type) := (Aug F × ℕ) × Mem Stack
def affix (x : AugStep F) :=
  store x.2 (x.1.1.1.1 + Wires.len x.1.1.2.2.1 - 1 - x.1.2)
    (Stack.cat x.1.1.2.1 (x.1.1.2.2.2 x.1.2))
def Attach : Row (AugStep F) (Mem Stack) :=
  fun x y t => 1 ≤ t ∧ ((x.1.1.2.2.2 x.1.2).1:ℝ) ≤ t ∧ y = affix x

theorem pay_attach : Bill F (Attach (F:=F)) := by
  apply Bill.uniform
  intro J a b t h
  have u : Budget t := fun j => (h j).1
  let p := fun x : AugStep F => (x.1.1.2.1,x.1.1.2.2.2 x.1.2)
  let f := fun x : AugStep F => Stack.cat (p x).1 (p x).2
  have y : Paid F a (fun j => f (a j)) t :=
    ((show Fixed F p by unfold p; circuit).paid a u).seq <|
      Stack.bill.paid (fun i => ⟨rfl,u i,(h i).2.1⟩)
  let q := fun x : AugStep F × Stack =>
    store x.1.2 (x.1.1.1.1.1 + Wires.len x.1.1.1.2.2.1 - 1 - x.1.1.2) x.2
  exact ((Paid.input.pair y).thenFixed (show Fixed F q by unfold q; circuit) u).congr
    (fun j => (h j).2.2.symm)

def Glue : Row (Aug F) Output := fun x y t =>
  1 ≤ t ∧ y = glue x.1 x.2.1 x.2.2 ∧ ∃ c : ℝ, 1 ≤ c ∧
    (∀ j < Wires.len x.2.2.1, ((x.2.2.2 j).1:ℝ) ≤ c) ∧ Wires.len x.2.2.1 * c ≤ t

theorem pay_glue : Bill F (Glue (F:=F)) := by
  apply Bill.uniform
  intro J a b t h
  have u : Budget t := fun j => (h j).1
  let n := fun x : Aug F => Wires.len x.2.2.1
  let f := fun x : Aug F => plant x.1 x.2.1 x.2.2
  have w : ∀ i, Pass n (fun x => x.1.2) Attach (a i) (f (a i) (n (a i))) (t i) := by
    intro i
    obtain ⟨k,_,c,m,p,r⟩ := h i
    exact ⟨k,f (a i),fun _ => c,rfl,rfl,fun j e => ⟨m,m,p _ e,rfl⟩,by simpa [n] using r⟩
  let y := (pay_pass (show Fixed F n by unfold n; circuit) (by circuit)
    pay_attach).paid w
  let z := fun x : Aug F × Mem Stack => (x.1.1.1 + Wires.len x.1.2.2.1,x.2)
  exact ((Paid.input.pair y).thenFixed (show Fixed F z by unfold z; circuit) u).congr
    (fun i => (h i).2.1.symm)

end NR15.Tier.OA
