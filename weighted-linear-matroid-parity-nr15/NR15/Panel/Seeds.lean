import NR15.Panel.Rows

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Gate

open NR53 NR15.DP Finset NR15.Root.Port
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {R V P H U W G E : Finset ℕ} {A B C Y : Columns F}
  {x y : Col F} {k n m i j r L N Q : ℕ} {e : ℝ} {χ s : ℕ → Bool}
  {D : Factors F}
variable {b c : Board} {t : Tape} {m₀ : Mem Bool} {β : Bool}
open Run
variable {D' : Factors F} {X Y₀ Z : Type} {f : ℕ → Bool}
variable {lo hi : ℕ} {a₀ : WP.Rows} {α : ℕ → ℕ}
open WP WP.Wire WP.Wire.Expense
open WP.Atlas WP.Line
variable {u : Spec} {d : Split} {a : Tags} {p : Design u b D t d a} {sens : Sensor F X}
  {x₀ : X} {δ τ : ℝ} {w₀ : ℕ}
variable {v : Mem (Vector F)} {l : Schedule} {rt : Reply F}
  {H₀ : Finset ℕ} {T : Caps} {o : Atlas (rows b) (cols b) (axis b D)}
  {opt : Option Test}
variable {mask : Mem Bool} {a' : Tags} {r₀ : Response}
open Alight
variable {w w' : Mem ℕ} {S H : Finset ℕ} {q₀ : Alight.Result} {f₀ : Fees} {θ : ℝ}

variable {b₀ : Board} {u₀ : ℕ} {v₀ : Verdict} {s₀ : Mem Bool}
namespace Panel
variable {a₁ a₂ : Page F} {J : ListId} {G₁ G₂ Z₁ : Grid F}


def eligible (c : Board) (s : Mem Bool) (i : ℕ) := Alight.chosen c i && s i
def switches (c : Board) (s : Mem Bool) := extract (eligible c s) (extent c)
def pivot (p : Mem Bool) (lo hi : ℕ) :=
  extract (fun i => p i && decide (lo ≤ i)) hi

theorem switch_list (w₁ : Swapped c E s₀) :
    Entries (sites c ∩ E) (switches c s₀) := by
  apply extract_spec
  intro i
  simp only [mem_inter,eligible,Bool.and_eq_true,chosen_iff]
  exact ⟨fun ⟨a,l⟩ => ⟨in_sites a,a,(w₁ _ (sites_col a)).mpr l⟩,
    fun ⟨_,a,l⟩ => ⟨a,(w₁ _ (sites_col a)).mp l⟩⟩

theorem pivot_list (z : ∀ i, mask i = true ↔ i ∈ P) (lo hi : ℕ) :
    Entries (pane P lo hi) (pivot mask lo hi) := by
  apply extract_spec
  intro i;simp only [mem_pane,Bool.and_eq_true,z,decide_eq_true_eq]
  tauto

theorem quick_switches : Quick F (fun z : Board × Mem Bool => extent z.1)
    (fun z => switches z.1 z.2) := by
  let n := fun z : Board × Mem Bool => extent z.1
  have u₁ := Quick.fixed (F:=F) n Fixed.var
  exact ((u₁.first.thenFixed (g:=extent) (by circuit)).pair
    ((u₁.first.after quick_chosen fun _ => le_rfl).pair u₁.second)).after
    (quick_extract (n:=fun x : ℕ × Mem Bool × Mem Bool => x.1)
      (g:=fun x => x.1.2.1 x.2 && x.1.2.2 x.2) (by circuit) (by circuit)) fun _ => le_rfl

theorem quick_pivot : Quick F (fun z : Mem Bool × ℕ × ℕ => z.2.2)
    (fun z => pivot z.1 z.2.1 z.2.2) :=
  quick_extract (n:=fun z : Mem Bool × ℕ × ℕ => z.2.2)
    (g:=fun v => v.1.1 v.2 && decide (v.1.2.1 ≤ v.2)) (by circuit) (by circuit)

def fresh (b₀ c : Board) (s : Mem Bool) (v : Mem (WP.Vector F)) (G : Grid F) :=
  tab (zeroRow F) (extent c) fun j =>
    if s j then G (chief c j) else WP.vec (v (chief b₀ j))

theorem quick_fresh :
    Quick F (fun z : (Board × Board) × Mem Bool × Mem (WP.Vector F) × Grid F =>
      extent z.1.1+extent z.1.2)
      (fun z => fresh z.1.1 z.1.2 z.2.1 z.2.2.1 z.2.2.2) := by
  let M := (Board × Board) × Mem Bool × Mem (WP.Vector F) × Grid F
  let n := fun z : M => extent z.1.1+extent z.1.2
  have u₁ := Quick.fixed (F:=F) n Fixed.var
  have p₁ := u₁.first.first.after quick_marks (fun _ => Nat.le_add_right ..)
  have p₂ := u₁.first.second.after quick_marks (fun _ => Nat.le_add_left ..)
  exact (u₁.pair (p₁.pair p₂)).after
    (tab_quick (n:=fun x : M × Mem ℕ × Mem ℕ => extent x.1.1.2) (z:=fun _ => zeroRow F)
      (f:=fun x => if x.1.1.2.1 x.2 then x.1.1.2.2.2 (seed x.1.2.2 x.2) else
        WP.vec (x.1.1.2.2.1 (seed x.1.2.1 x.2)))
      (by unfold M;circuit) (by circuit) (by unfold M;circuit))
    (fun _ => Nat.le_add_left ..)
end Panel
end NR15.Gate
