import NR15.Alight.Ranks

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
variable {w : Mem ℕ} {K : Mem ℕ} {sl : Span} {S H : Finset ℕ} {j₀ : ℕ}
  {h : ℕ}
namespace Alight

abbrev Fees := (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) × ℕ
def fees (N Q h r b c a : ℕ) : Fees := ((N,Q),(h,r),(b,c),a)
def baseN (f : Fees) := f.1.1
def baseQ (f : Fees) := f.1.2
def heap (f : Fees) := f.2.1.1
def baseR (f : Fees) := f.2.1.2
def piece (f : Fees) := f.2.2.1.1
def block (f : Fees) := f.2.2.1.2
def size (f : Fees) (β : Bool) := if β then f.2.2.2 else piece f

abbrev Layout := Board × (Mem ℕ × Mem ℕ) × Rows
def map (b : Board) (w : Mem ℕ) : Layout := (b,(marks b,heads b w),fullRows b)
abbrev Raw (F X : Type) := ((Fees × Layout) × Factors F × X) × ℕ × Mem ℕ
def raw (f : Fees) (b : Board) (D : Factors F) (x : X) (w : Mem ℕ) (lo : ℕ) (K : Mem ℕ) :
    Raw F X := (((f,map b w),D,x),lo,K)
def info (v : Raw F X) := v.1.1.1
def layout (v : Raw F X) := v.1.1.2
def index (v : Raw F X) (j : ℕ) := (layout v).2.1.2 j
def board (v : Raw F X) := (layout v).1
def hueAt (v : Raw F X) (j : ℕ) := ink (board v) j
def rowsAt (v : Raw F X) (β : Bool) := side (layout v).2.2 β
def name (v : Raw F X) (i : ℕ) := seed (layout v).2.1.1 i
def addr (v : Raw F X) (j k : ℕ) := index v j - (k+1)
def pos (v : Raw F X) (j k : ℕ) := (rowsAt v (hueAt v j)).2 (addr v j k)
def axis₀ (v : Raw F X) := v.1.2.2
def cut (v : Raw F X) := v.2.1
def tell (v : Raw F X) (j k : ℕ) (m : F) :=
  let i := pos v j k
  if decide (k < index v j) && decide (cut v ≤ i) && decide (cut v ≤ name v i) &&
    decide (m ≠ 0) then name v i else j
def read (s : Sensor F X) (v : Raw F X) (j k : ℕ) :=
  s.value (axis₀ v) j (pos v j k)

theorem quick_read (s : Sensor F X) :
    Quick F (fun v : Raw F X × ℕ × ℕ => s.width (axis₀ v.1))
    (fun v => read s v.1 v.2.1 v.2.2) :=
  Quick.bind _ (f:=fun v : Raw F X × ℕ × ℕ => (axis₀ v.1,v.2.1,pos v.1 v.2.1 v.2.2))
    (by circuit) s.cell (fun _ => rfl)

def probe (s : Sensor F X) : Sponsor.Probe F (Raw F X) where
  width := fun v => s.width (axis₀ v)
  edge := fun v j k => tell v j k (read s v j k)
  cell := ((Quick.fixed _ Fixed.var).pair (quick_read s)).thenFixed
    (g:=fun v : (Raw F X × ℕ × ℕ) × F => tell v.1.1 v.1.2.1 v.1.2.2 v.2) (by circuit)

variable {f₀ : Fees}
theorem pos_eq (v : j < extent b) :
    pos (raw f₀ b D x₀ w lo K) j k = spot b w j k := by
  change (seq b (ink b j)).2 (heads b w j - (k+1)) = _
  rw [heads_eq v];rfl

theorem edge_eq (v : j < extent b) :
    (probe sens).edge (raw f₀ b D x₀ w lo K) j k = wire b w lo (sens.value x₀) j k := by
  change tell (raw f₀ b D x₀ w lo K) j k (read sens (raw f₀ b D x₀ w lo K) j k) = _
  unfold tell read
  rw [pos_eq v]
  have h₀ : index (raw f₀ b D x₀ w lo K) j = cutoff b w j := heads_eq v w
  rw [h₀];rfl

theorem quick_map :
    Quick F (fun v : Board × Mem ℕ => extent v.1) (fun v => map v.1 v.2) := by
  have z := Quick.fixed (F:=F) (fun v : Board × Mem ℕ => extent v.1) Fixed.var
  have g := (z.first.thenFixed (g:=fun b => (b,0,extent b)) (by circuit)).after quick_panel
    (fun _ => le_rfl)
  exact z.first.pair (((z.first.after quick_marks fun _ => le_rfl).pair quick_heads).pair g)

end Alight
end NR15.Gate
