import NR15.Root.StockStart

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.Fieldwork
open NR53.Wedge
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {F I J : Type} [Field F] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {Y : J → Type} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
  {a b c o : ∀ i, Y i} {rank : ∀ i, Y i → ℕ} {i j : J} {k : I} {X : Finset J} {Z U W : Finset I}
  {M : Matrix (Plain I Y) (Plain I Y) F}
  {K B : Matrix (Axis I Y) (Axis I Y) F} {χ : Axis I Y → Bool}
  {S T Q D E G : Finset (Axis I Y)} {x y z : Axis I Y} {h p : Axis I Y → Axis I Y}
open Vault
variable [DecidableEq F] {γ : Plain I Y → Bool} {id : Plain I Y → ℕ}
    {v : Port.View F} {y₀ : Port.Answer} {s t : Stack} {l n m : ℕ}
    {D₀ : Port.Factors F} {A L : Grid F} {ε : ℝ}

open Port

theorem quick_list {X : Type} {f : X → ℕ} : Fixed F f →
    Quick F f (fun x => listBelow (f x)) := fun u =>
  (Quick.fixed _ u).pair (Index.tabQuick u (by circuit)
    (show Fixed F (fun x : X × ℕ => x.2) by circuit))

def bootFee (v : View F) := 2 * (total v + 1) * (black v + 1)

theorem quick_firstRows : Quick F bootFee (firstRows (F:=F)) := by
  have p : Quick F bootFee (fun v : View F => listBelow (black v)) :=
    (quick_list (show Fixed F (black (F:=F)) by circuit)).enlarge (fun v => by unfold bootFee; nlinarith)
  have q : Quick F bootFee (fun v : View F => listBelow (total v)) :=
    (quick_list (show Fixed F (total (F:=F)) by circuit)).enlarge (fun v => by unfold bootFee; nlinarith)
  have x := (p.pair q).pair (Quick.fixed bootFee (show Fixed F (Port.row (F:=F)) by circuit))
  exact x.after (quick_unfold (f:=fun a : Place F => a.2)
    (show Fixed F (fun a : Place F => a.1.1) by circuit)
    (show Fixed F (fun a : Place F => a.1.2) by circuit)
    (show Fixed F (fun a : (Place F × ℕ) × ℕ => a.1.1.2 a.1.2 a.2) by circuit)
    (b:=fun a => (a.1.1.1+1)*(a.1.2.1+1)) (fun _ => le_rfl))
    (fun v => by simp only [listBelow,bootFee]; nlinarith)

theorem quick_startGrid : Quick F bootFee (startGrid (F:=F)) :=
  (((Quick.fixed bootFee (show Fixed F (total (F:=F)) by circuit)).pair quick_firstRows).after
    quick_patch (fun v => by dsimp [bootFee]; nlinarith)).thenFixed
    (show Fixed F (Vault.nil (F:=F)) by circuit)

def boot (F : Type) [Field F] [DecidableEq F] : Job F (View F) (Factors F) :=
  Job.fast _ _ quick_startGrid

theorem boot_runs : (boot F).Runs v (startGrid v) (bootFee v + 1) := ⟨rfl,le_rfl⟩

end NR15.Root.Board
