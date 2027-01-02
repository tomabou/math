import NR15.Panel.Issue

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

def emptyPage (F : Type) [Field F] : Page F :=
  ((0,fun _ => 0),fun _ => zeroRow F,(fun _ => zeroRow F),fun _ => zeroRow F)

abbrev Route (F : Type) := ((Limits × Split) × Board × Mem ℕ) × Mem (Page F) × Tools F
def route (σ m : ℕ) (d : Split) (c : Board) (w : Mem ℕ) (pages : Mem (Page F))
    (z : Tools F) : Route F := ((((σ,m),d),c,w),pages,z)
def steps (z : Route F) := z.1.1.2.1
def one (a : Route F × ℕ) : Portion F :=
  let z := a.1
  applyOne z.1.1.1.1 z.1.1.1.2 z.1.2.1 z.1.2.2
    (bar z.1.1.2 a.2) (bar z.1.1.2 (a.2+1)) (z.2.1 a.2) z.2.2

def sequence (k : ℕ) (δ : ℝ) : Row (Route F) (Mem (Page F)) :=
  series steps (fun _ => emptyPage F) (fun z => renew k δ (one z))

theorem bill_sequence (k : ℕ) (s : 0 < δ) :
    Bill F (sequence (F:=F) k δ) := by
  apply bill_series (by circuit) (by circuit)
  apply Bill.uniform
  intro I a y T r
  have h : Budget T := fun i => (r i).2.1
  exact ((show Fixed F (one (F:=F)) by circuit).paid a h).seq
    ((bill_renew k s).paid r)

def localCount (P : Finset ℕ) (d : Split) (j : ℕ) :=
  (pane P (bar d j) (bar d (j+1))).card

theorem pieces (h : Division b d) (P : Finset ℕ) (x : n ≤ d.1) :
    ∑ j ∈ range n, localCount P d j ≤ (P.filter fun i => i < bar d n).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    refine le_trans (Nat.add_le_add_right (ih (Nat.le_of_succ_le x)) _) ?_
    unfold localCount
    rw [← card_union_of_disjoint (by
      apply disjoint_left.mpr
      exact fun _ v k => (mem_filter.mp v).2.not_ge (mem_pane.mp k).2.1)]
    apply card_le_card
    intro i z
    rcases mem_union.mp z with r|r
    · exact mem_filter.mpr ⟨(mem_filter.mp r).1,((mem_filter.mp r).2.trans_le (h.step n x))⟩
    exact mem_filter.mpr ⟨(mem_pane.mp r).1,(mem_pane.mp r).2.2⟩

def deposit (ψ : ℝ) (d : Split) (p : Mem (Page F)) :=
  ∑ j ∈ range d.1, (len (p j):ℝ)*ψ

def Kept (σ : ℕ) (b : Board) (D : Factors F) (d : Split) (p : Mem (Page F)) :=
  ∀ j < d.1, Good σ (p j) ∧ Exact b D (bar d j) (bar d (j+1)) (cell (p j))

def SeenAll (σ : ℕ) (b : Board) (D : Factors F) (d : Split) (p : Mem (Page F)) :=
  ∀ j < d.1, Good σ (p j) ∧ Honest b D (bar d j) (bar d (j+1)) (cell (p j))

theorem SeenAll.trim (h : SeenAll σ b D d pages) (g : Settled b D mask) :
    Kept σ (keep b mask) D d pages :=
  fun j l => ⟨(h j l).1,(h j l).2.trim g⟩

end Panel
end NR15.Gate
