import NR15.Root.PairPlan

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Roll
open NR53 NR15.Run Finset NR15.Root.Flag Flag.Symbol Flag.Symbol.Sheet
open NR15.Root.Index (Job)
open NR15.Root.Booth NR15.Root.Loom NR15.DP NR53.Skew Matrix Module
open NR15.Root.Flag.Wires (evaluate write)

variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {i j k l a b c m n p q r h : ℕ} {d u z : Bool}
    {v : ℕ → I → F} {f g : I → F} {χ : I → Bool} {price : I → ℤ} {η : ℕ → Finset I}
    {K : Matrix I I F} {owner : I → I} {ρ : I → ℕ} {G : Finset I} {e : I → ℕ}
    {X D V R : Finset ℕ} {S T Q U : Finset I}
    {J J₁ J₂ : Net.Plan} {B : Block I F} {W : Stages I F} {Y : Sequence I F}

variable {w : Rack I F}

open DNS DNS.Spine
open NR15.Root.Index (Schema device)
variable {v₁ : Seed F} {f₁ : Mem F} {pre : Leads F} {C : Wires.Code F}
    {Δ : Mem F × Grid F} {j₀ k₀ : I}

abbrev Copy (F : Type) := Lens F × Forms F
def tally (v : Copy F) := size v.1.1
def clan (v : Copy F) := (large v.1.2.1).2
def scale (v : Copy F) := tally v + clan v

theorem gather {α β : Type} {c t : α → ℕ} {f : α → β} (h : Quick F t f)
    (q : ∀ x, t x ≤ c x) : Quick F c f :=
  Paid.mono h fun x => by gcongr; exact q x

theorem quick_fence :
    Quick F (tally (F:=F)) (fun x => fence x.1.1 x.2 (tally x)) := by
  exact payScan (by circuit) (by circuit)
    (show Fixed F (fun x : (Copy F × ℕ) × ℕ =>
      if member x.1.1.1.1 x.1.1.2 x.1.2 then x.1.2 else x.2) by circuit)
    (Quick.unit _) (fun _ => by simp)

theorem quick_heads :
    Quick F (tally (F:=F)) (fun x => heads x.1.1 x.2) := by
  exact payScan (show Fixed F (tally (F:=F)) by circuit) (by circuit)
    (show Fixed F (fun x : (Copy F × ℕ) × Stack =>
      if chief x.1.1.1.1 x.1.1.2 x.1.2 then x.2.push x.1.2 else x.2) by circuit)
    (Quick.unit _) (fun _ => by simp)

theorem quick_bit :
    Quick F (tally (F:=F)) (fun x => stamp x.1.1 x.2) :=
  Index.tabQuick (by circuit) (by circuit)
    (show Fixed F (fun x : Copy F × ℕ => idle x.1.1.1 x.1.2 x.2) by circuit)

theorem quick_tick :
    Quick F (tally (F:=F)) (fun x => ticks x.1.1 x.2) :=
  Index.tabQuick (by circuit) (by circuit)
    (show Fixed F (fun x : Copy F × ℕ => member x.1.1.1 x.1.2 x.2) by circuit)

theorem quick_links :
    Quick F (tally (F:=F)) (fun x => links x.1.1 x.2) :=
  Index.tabQuick (by circuit) (by circuit)
    (show Fixed F (fun x : Copy F × ℕ => assign x.1.1.1 x.1.2 x.2) by circuit)

/-- Schema fields that can be reused for all private column devices. -/
abbrev Body := Mem ℕ × Mem ℕ × Mem Bool × Mem Bool
def body (x : Copy F) : Body := (schema x.1.1 x.1.2.1 x.2 (large x.1.2.1)).2.2

theorem quick_body :
    Quick F (scale (F:=F)) body := by
  have ids := Index.tabQuick (show Fixed F (clan (F:=F)) by circuit)
    (show Fixed F (fun _ : Copy F => (0:ℕ)) by circuit)
    (show Fixed F (fun v : Copy F × ℕ => v.2) by circuit)
  exact (Quick.fixed _ (by circuit)).pair
    ((gather ids (fun _ => Nat.le_add_left ..)).pair
      (gather (quick_tick.pair quick_bit) (fun _ => Nat.le_add_right ..)))

end NR15.Root.Roll
