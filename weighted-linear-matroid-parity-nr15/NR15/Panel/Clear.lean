import NR15.Panel.Reread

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
variable {kr : WP.Batch.Kernel F X} {dr : WP.Batch.Driver X} {m₀₀ : Mem ℕ}


def blank (b : Board) (v : Mem (WP.Vector F)) : Page F :=
  ((0,fun _ => 0),tab (zeroRow F) (extent b) (fun j => WP.vec (v (chief b j))),
    (fun _ => zeroRow F),fun _ => zeroRow F)

theorem cleared (z : j ∈ cols b) (v : Mem (WP.Vector F)) (i : ℕ) :
    cell (blank b v) j i = WP.vec (v (chief b j)) i := by
  simp only [cell,len,blank,sum_range_zero,sub_zero,entry,tab_in _ _ (row.mp (Gate.sub _ z)).1]

theorem flush (z : Firm b D) (u₁ : upper b D w) (g : Honest b D lo hi (kr.raw dr)) :
    Honest b D lo hi (cell (blank b (taken kr dr b w lo hi))) := by
  intro j r i m l _
  have f₁ := z.same _ ((origin b).mem _ r.1) _ r.1 (chief_family r.1)
  rw [cleared r.1]
  by_cases h : chief b j ∈ sights b w lo hi
  · exact (sample z g h m l).trans (f₁.2 _ m.member)
  rw [missing h]
  have e := le_of_not_gt (mt (includes z u₁ r) h)
  symm
  exact by_contra fun q => (e.trans l).not_gt (lit_tip ⟨m,q⟩)

theorem initialized (y : New.Accurate u b D) (z : Settled b D mask) :
    ∀ j ∈ cols (keep b mask), ∀ i ∈ rows (keep b mask),
      cell (blank b (New.vectors u b D (sources b))) j i = axis (keep b mask) D j i := by
  intro j t i m
  have a₂ := z.tr t
  have r := (origin b).mem _ a₂
  have p₁ : chief b j ∈ New.arrivals b (sources b) := mem_filter.mpr
    ⟨chief_mem a₂,(col.mp r).2⟩
  rw [cleared a₂,(New.firmData y.firm y.fit p₁).cells,
    (y.firm.same _ r _ a₂ (chief_family a₂)).2 _ (z.mem m),z.eq t m]

theorem quick_blank :
    Quick F (fun z : Board × Mem (WP.Vector F) => extent z.1) (fun z => blank z.1 z.2) := by
  let n := fun z : Board × Mem (WP.Vector F) => extent z.1
  have y := Quick.fixed (F:=F) n Fixed.var
  have h := y.first.after quick_marks fun _ => le_rfl
  have q := (y.pair h).after (tab_quick (n:=fun x : (Board × Mem (WP.Vector F)) × Mem ℕ =>
    extent x.1.1) (z:=fun _ => zeroRow F)
    (f:=fun x => WP.vec (x.1.1.2 (seed x.1.2 x.2))) (by circuit) (by circuit) (by circuit))
    (fun _ => le_rfl)
  exact q.thenFixed (g:=fun w => (((0,fun _ => 0),w,(fun _ => zeroRow F),fun _ => zeroRow F) : Page F))
    (by circuit)

end Panel
end NR15.Gate
