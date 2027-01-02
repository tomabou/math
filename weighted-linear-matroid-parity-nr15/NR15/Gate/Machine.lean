import NR15.Gate.Design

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
variable {D' : Factors F} {X Y₀ Z : Type} {f : ℕ → Bool} {z : ℕ × Mem ℕ}
variable {lo hi : ℕ} {a₀ : WP.Rows} {α : ℕ → ℕ}
open WP WP.Wire WP.Wire.Expense
open WP.Atlas WP.Line
variable {u : Spec} {d : Split} {a : Tags} {p : Design u b D t d a} {sens : Sensor F X}
  {x₀ : X} {δ τ : ℝ} {w₀ : ℕ}

def dims (u : Spec) (D : Factors F) : Batch.Dims :=
  (radix u,short u,chunk u,width D)
def machine (u : Spec) (b : Board) (D : Factors F) :=
  driver (radix u) (short u) (chunk u) b D
def settings (F : Type) [Field F] (u : Spec) (b : Board) (t : Tape)
    (d : Split) (a : Tags) (x : X) (j : ℕ) : Back.Settings F X :=
  let l := bar d j
  let h := bar d (j+1)
  (((stripe u d j,scale u),0,0),(((height u,scale u),l,h),panel b l h,x),
    startFile F (tall u) l h (colorAt u b t) a.2,sheet (tall u) (short u) b)
def tile (u : Spec) (b : Board) (D : Factors F) (t : Tape)
    (d : Split) (a : Tags) (x : X) (j : ℕ) : Card F X (Link F) :=
  let g := settings F u b t d a x j
  ((init g a.1,g,Back.emptyIndex F),machine u b D)

def tabCards (u : Spec) (b : Board) (D : Factors F) (t : Tape)
    (d : Split) (a : Tags) (x : X) :=
  let f := tile u b D t d a x
  tab (f 0) d.1 f

def rack (u : Spec) (b : Board) (D : Factors F) (t : Tape)
    (d : Split) (a : Tags) (x : X) (v : Mem (Msg F)) : Pack F X (Link F) :=
  ((d.1,tabCards u b D t d a x),v,conf u b,original F a.1)

theorem cardAt (w : i < d.1) (u : Spec) (b : Board) (D : Factors F) (t : Tape)
    (a : Tags) (x : X) :
    tabCards u b D t d a x i = tile u b D t d a x i := tab_in _ _ w

theorem stripe_le (u : Spec) (d : Split) (i : ℕ) : stripe u d i + tall u ≤ chips u d := by
  rw [stripe,chips,← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_right (min_le_right i d.1) 2)

theorem stripe_next (u : Spec) (h : i < d.1) : stripe u d i + tall u = stripe u d (i+1) := by
  rw [stripe,stripe,min_eq_left h.le,min_eq_left h,← Nat.succ_mul]

namespace Design

def model (p : Design u b D t d a) : Model (rows b) (cols b) (axis b D) where
  dag := p.legal.dag
  old := seed a.1
  heads := p.saved.origin.toHeads
  hue := hue b
  ink := colorAt u b t
  tickets := tall u
  names := chips u d
  small := fun _ y => p.low (sub b y)
  ordered := Nat.le_mul_of_pos_left _ (by omega)
  energy := spanAt (tall u) (short u)
  conf := conf u b
  valid := p.pos
  mono := fun _ g => p.pure g
  heap := p.heap

theorem stock (p : Design u b D t d a) : Stock p.model a.1 a.2 :=
  ⟨fun i g => by change colorAt u b t i = false; rw [colorAt,inks,tab_out _ _ (show tall u ≤ i from g)],rfl,p.saved.origin,p.saved.stable,p.saved.tips⟩

def level (p : Design u b D t d a) (j : ℕ) : Level p.model :=
  ⟨bar d j,stripe u d j,Nat.le_mul_of_pos_left _ (Nat.succ_pos _),stripe_le ..⟩

theorem bottom (p : Design u b D t d a) : Bottom (p.level 0) := by
  refine ⟨Gate.valid b,?_,?_⟩
  · intro i h
    change i < bar d 0
    rw [p.groups.bottom]
    rw [source_rows] at h
    exact (mem_pane.mp h).2.2
  intro i h
  exact p.groups.bottom.le.trans (col.mp h).2
end Design

end NR15.Gate
