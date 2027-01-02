import NR15.Panel.Seeds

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


abbrev Inputs (F : Type) := ((Board × Factors F) × ListId) ×
  Change F × Board × Mem (WP.Vector F)
def inputs (b : Board) (D : Factors F) (J : ListId) (c : Board) (D' : Factors F)
    (s : Mem Bool) (Y : Grid F) (b₀ : Board) (v : Mem (WP.Vector F)) : Inputs F :=
  (((b,D),J),((c,D'),s,Y),b₀,v)
abbrev Payload (F : Type) := Grid F × Grid F × Grid F
def load (x : Inputs F) : Payload F :=
  let y := x.2.1
  let j := switches y.1.1 y.2.1
  (fresh x.2.2.1 y.1.1 y.2.1 x.2.2.2 (shifted (y.1,j)),
    slope (extent y.1.1) y.2.2 x.1.2,picked x.1)
def cost (x : Inputs F) :=
  let y := x.2.1
  extent x.2.2.1 + extent y.1.1 + lifts (y.1,switches y.1.1 y.2.1) +
    x.1.2.1 * (extent y.1.1+1) + lifts x.1

theorem quick_load : Quick F cost (load (F:=F)) := by
  let n := cost (F:=F)
  have z := Quick.fixed (F:=F) n Fixed.var
  have y := z.second.first
  have j := (y.first.first.pair y.second.first).after quick_switches
    (fun _ => by dsimp only [n,cost];omega)
  have q := (y.first.pair j).after quick_shifted (fun _ => by dsimp only [n,cost];omega)
  have v := (z.second.second.first.pair y.first.first).pair
    (y.second.first.pair (z.second.second.second.pair q))
  have t₀ := v.after quick_fresh (fun _ => by dsimp only [n,cost];omega)
  have e := ((y.first.first.thenFixed (g:=extent) (by circuit)).pair y.second.second).pair z.first.second
  have w₁ := e.after quick_slope (fun _ => by dsimp only [n,cost];omega)
  exact t₀.pair (w₁.pair (z.first.after quick_picked (fun _ => Nat.le_add_left ..)))

structure Loaded (b : Board) (D : Factors F) (c : Board) (D' : Factors F) (n : ℕ)
    (P E : Finset ℕ) (Y : Grid F) (x : Payload F) : Prop where
  changed : ∀ j ∈ cols c, j ∈ E → ∀ i ∈ rows c, x.1 j i = axis c D' j i
  new : ∀ j ∈ cols c, j ∉ E → n ≤ j → ∀ i ∈ rows c, x.1 j i = axis b D j i
  left : ∀ k ∈ P, ∀ i ∈ rows c, x.2.1 k i = Y i k
  right : ∀ k ∈ P, ∀ j ∈ cols c, x.2.2 k j = axis b D j k

theorem loaded (h : Moves b D c D' x y P E B Y) (z : Entries P J)
    (e : Swapped c E s₀) (l : Horizon.Link b₀ b D n v) :
    Loaded b D c D' n P E Y (load (inputs b D J c D' s₀ Y b₀ v)) := by
  refine ⟨?_,?_,fun _ k _ u => slope_at z k (row.mp u).1,fun _ u _ g => picked_at z u (h.tr g)⟩
  · intro j g m i a₀
    have w₁ := (origin c).mem _ g
    have t₀ := chief_family g
    have r := (h.consistent _ w₁ _ g t₀).2.mpr m
    change fresh b₀ c s₀ v (shifted ((c,D'),switches c s₀)) j i = _
    rw [fresh,tab_in _ _ (row.mp (Gate.sub _ g)).1,ite_eq_left ((e j g).mpr m)]
    rw [shifted_at (switch_list e) (mem_inter.mpr ⟨chief_mem g,r⟩) a₀,h.same _ w₁ _ g t₀ _ a₀]
  intro j g m a₂ i a₀
  change fresh b₀ c s₀ v (shifted ((c,D'),switches c s₀)) j i = _
  rw [fresh,tab_in _ _ (row.mp (Gate.sub _ g)).1,ite_eq_right (mt (e j g).mp m)]
  exact l.get _ (h.tr g) a₂ _ (h.mem a₀)

end Panel
end NR15.Gate
