import NR15.Panel.Glass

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

variable {M q σ K : ℕ} {φ ψ : ℝ} {payload : Payload F}
variable {pages pages' : Mem (Page F)}

theorem quick_block :
    Quick F (fun z : Split × ℕ => z.1.1+1) (fun z => block z.1 z.2) := by
  have p := Quick.seeked (F:=F) (f:=before) (b:=fun _ => 0) (n:=fun z => z.1.1)
    (Quick.fixed _ (by circuit)) (by circuit)
  exact (p.enlarge (e':=fun z => z.1.1+1) (fun _ => by simp)).thenFixed
    (g:=fun i => i-1) (by circuit)

abbrev Record (F : Type) := (ℕ × Board) × Split × Mem (Page F)
def inspect (s : Record F) := glass s.1.1 s.1.2 s.2.1 s.2.2
def reads (s : Record F) := extent s.1.2 * (s.2.1.1+1+1)

theorem quick_inspect : Quick F reads (inspect (F:=F)) := by
  have p := Quick.fixed (F:=F) (reads (F:=F)) Fixed.var
  let r := fun z : Record F × ℕ => (z.1.2.1,z.2)
  have f : Quick F (fun z : Record F × ℕ => z.1.2.1.1+1)
      (fun z => block z.1.2.1 z.2) :=
    (Quick.fixed _ (show Fixed F r by unfold r;circuit)).after quick_block fun _ => le_rfl
  exact p.first.first.pair ((table (n:=fun z : Record F => extent z.1.2)
    (b:=fun z => z.2.1.1+1) (z:=fun _ => 0) (by circuit) (by circuit) f).pair p.second.second)

def adjust (d : Split) (m : ℕ) : Split :=
  (d.1,store (tab 0 d.1 (fun j => min (bar d j) m)) d.1 m)

theorem adjusted (d : Split) (m : ℕ) (j : ℕ) (h : j < d.1) :
    bar (adjust d m) j = min (bar d j) m := by
  simp only [bar,adjust,store_other _ _ h.ne,tab_in _ _ h]

theorem adjusted_end (d : Split) (m : ℕ) : bar (adjust d m) d.1 = m := by
  simp only [bar,adjust,store_same]

theorem quick_adjust :
    Quick F (fun z : Split × ℕ => z.1.1) (fun z => adjust z.1 z.2) := by
  let n := fun z : Split × ℕ => z.1.1
  have p := Quick.fixed (F:=F) n Fixed.var
  have t := tab_quick (F:=F) (n:=n) (z:=fun _ => 0)
    (f:=fun x => min (bar x.1.1 x.2) x.1.2) (by unfold n;circuit) (by circuit) (by circuit)
  exact (p.pair t).thenFixed (g:=fun z => (z.1.1.1,store z.2 z.1.1.1 z.1.2)) (by circuit)

theorem preserves (h : Division b d) (e : 0 < d.1)
    (f : sources c = sources b) (g : sources c ≤ extent c) :
    Division c (adjust d (extent c)) := by
  refine ⟨by rw [adjusted _ _ _ e,h.bottom,← f,min_eq_left g],adjusted_end ..,?_⟩
  intro j l
  change j < d.1 at l
  rw [adjusted _ _ _ l]
  rcases (Nat.succ_le_of_lt l).eq_or_lt with r|r
  · rw [show j+1 = d.1 from r,adjusted_end];exact min_le_right ..
  rw [adjusted _ _ _ r]
  exact min_le_min_right _ (h.step _ l)

end Panel
end NR15.Gate
