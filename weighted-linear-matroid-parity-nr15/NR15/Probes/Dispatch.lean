import NR15.Probes.Rates

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.WP


open NR53 NR15.Run NR15.DP Finset Run.Flow Atlas
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y Z S W P : Type}
  {R V G H : Finset ℕ} {A : Columns F} {K ρ fee ε : ℝ} {B d n k j i : ℕ}
  {chan : Channel F Z} {z : Z} {z₀ z₁ : Z × Hub F} {r r₀ r₁ : Reply F}
  {sens : Sensor F X} {conf : Source.Params} {m : Msg F} {l : List (Msg F)}
open Line
variable {M : Model R V A} {D : Level M} {J : Zone D X}
  {box : Station D Z Y} {p q : Atlas R V A}
namespace Wire

variable {g : UnitGear F S} {a : UnitGear F X} {b : UnitGear F Y} {v : X → S}
  {sys : Net F S g} {s₀ : X}
  {st : Act X (Msg F)}

open Batch (Mode Kernel Driver Params Marks Page channel params delay waitMax markStep pageStep
  marked filled Plan pageGear)
open Pass (UnitA UnitB Feed Cabinet)
variable {core : Kernel F P} {driver : Driver P} {clk : Mode}
  {slack : 0 < ε} {front : Front.State F X} {table : Back.Index F}

variable {marks tips : Mem ℕ} {T : Caps} {u : Pack F X P}
open WP.Front (Book Fit Sync minId)
variable {w : Stock M marks tips} {e : Installed J sens tips}
variable {y : Y}
open Pass (entitled reserveHot loadCost score privateFee)
variable {span cost₀ cost₁ : Widths}
variable {C : Columns F} {vecs : Mem (Vector F)} {o : Atlas R V A} {ledger : Log F}
local notation "sys₀" => net sens core d slack u B K ρ
variable {t : Test} {xs ys : Schedule} {root : ℕ} {ys₀ : Y} {f : Caps → ℕ}
variable {opt : Option Test} {rep : ℕ → ℕ} {β : Bool}


theorem extend {n₀ : ℕ} (h : executes sens core d slack (u,B,n) r fee) (w : n ≤ n₀) :
    executes sens core d slack (u,B,n₀) r fee := by
  obtain ⟨a,b,c,f,g,h,xs,m,e₀,o₀,e₁,e₂,e₃,t₀,e₄⟩ := h
  exact ⟨a,b,c,f,g,h,xs,m,e₀,o₀,e₁,e₂,e₃,t₀.trans w,e₄⟩

def capacity (M : Model R V A) (j n : ℕ) (span cost : Widths) :=
  quote M j n span cost (fun _ => range M.tickets) + 2

theorem ticket_max (a : Table D G C vecs) (H : Finset ℕ) (q : Atlas R V A) (β : Bool) :
    (charges D G H q β).card ≤ (range M.tickets).card := by
  apply card_le_card
  intro i h
  rcases mem_union.mp h with h|h
  · exact mem_range.mpr (M.small i (M.heads.leaders_iff.mp
      (mem_colored.mp (paid_iff.mp h).1).1).1)
  exact mem_range.mpr (a.small i (mem_colored.mp h).1)

theorem subset_max (M : Model R V A) (j n : ℕ) (span cost : Widths)
    (a : ∀ β, (T β).card ≤ (range M.tickets).card) :
    quote M j n span cost T + 2 ≤ capacity M j n span cost :=
  Nat.add_le_add_right (Nat.add_le_add_left (volume_le a) _) _

def rounds (price B scale : ℕ) := price / scale / B + 2
def total (L price B scale : ℕ) (K ρ : ℝ) :=
  1 + (L:ℝ) + finalFee L (rounds price B scale) B K ρ

theorem shows_prefix {f₀ : Mem (Msg F)} {l₀ : List (Msg F)} (a : Shows f₀ l₀)
    (b : List.IsPrefix l l₀) : Shows f₀ l := by
  obtain ⟨tail,rfl⟩ := b
  exact fun i h => (a _ (by simp;omega)).trans (List.getElem_append_left h)

variable {steps : ℕ → Level M} {cost : ℕ → Widths}
def endQuote (M : Model R V A) (u : Pack F X P) (xs : Schedule)
    (span : Widths) (cost : ℕ → Widths) (T : Caps) :=
  quote M (layers u) xs.length span (cost (layers u)) T

structure RunResult (M : Model R V A) (G : Finset ℕ) (C : Columns F) (xs : Schedule)
    (q : Atlas R V A) (r : Reply F) (H : Finset ℕ) (T : Caps) (opt : Option Test)
    (u : Pack F X P) (span : Widths) (cost : ℕ → Widths) : Prop
    extends Solved M G C xs q r H T opt where
  depth_le : depth r * M.scale ≤ endQuote M u xs span cost T
  tickets : ∀ β, (T β).card ≤ (range M.tickets).card

end Wire
end NR15.WP
