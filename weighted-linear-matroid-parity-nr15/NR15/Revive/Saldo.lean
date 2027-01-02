import NR15.Revive.Action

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

def restore (u : Spec) (c : Board) (keys : Mem ℕ) :=
  tableKeys ((tall u,transit c),keys)
def units (b : Board) (w : Mem ℕ) (β : Bool) :=
  colored (ink b) (leaders (cols b) (seed w)) β

def Potential (b : Board) (w : Mem ℕ) (t : Tape) (c : Board) (v : Mem ℕ)
    (P : Finset ℕ) (T : Caps) :=
  ∀ β, (T β).card + 2*(units c v β).card ≤
    2*(units b w β).card + 2*((Gather.chargeAt t β).card + (P ∩ cols b).card)

structure Saved (b : Board) (D : Factors F) (w : Mem ℕ) : Prop where
  init : Origin (cols b) (seed w)
  stable : Classes (rows b) (cols b) (axis b D) (seed w)
  copies : Coarsens (cols b) (family b) (seed w)

theorem Saved.stored {w : Mem ℕ} {tips : Mem ℕ} (h : Saved b D w)
    (t : ∀ i ∈ cols b, EndAt (rows b) (axis b D i) (tips i)) :
    Stored b D (w,tips) := ⟨h.init,h.stable,h.copies,fun _ v _ => t _ v⟩

theorem Design.units (p : Design u b D t d a) (β : Bool) :
    old p.model β = Gate.units b a.1 β := by
  ext i
  change i ∈ colored p.model.ink (leaders (cols b) p.model.old) β ↔
    i ∈ colored (ink b) (leaders (cols b) p.model.old) β
  rw [mem_colored,mem_colored]
  apply and_congr_right
  intro h
  have r := (p.model.heads.leaders_iff.mp h).1
  rw [show p.model.ink i = ink b i from p.ink_at (sub b r)]

theorem Done.saved (w : Done p v o rt H₀ T opt)
    (eq : cols b ∩ rows c = cols c)
    (copy : ∀ i ∈ cols c, ∀ j ∈ cols c, family c i = family c j → family b i = family b j)
    (h : Retained p.model (ticketSet b t) (rows c) P rt (axis c D') (ink c) (transit c) T) :
    let r := restore u c (readerKeys p.model rt)
    Saved c D' r ∧ Potential b a.1 t c r P T := by
  intro r
  have u₁ : Mask (cols b ∩ rows c) (transit c) := fun _ => by rw [eq];exact tr_iff
  have g := (w.outcome.reindex u₁).2
  rw [eq] at g
  unfold Retained at h
  rw [eq] at h
  have ded (i : ℕ) (m : i ∈ cols c) : i ∈ cols b :=
    (mem_inter.mp (show i ∈ cols b ∩ rows c by rw [eq];exact m)).1
  refine ⟨⟨h.1,h.2.1,?_⟩,?_⟩
  · intro i l j z e
    apply (g i l j z).mp
    have q : p.model.old i = p.model.old j := p.saved.copies i (ded i l) j (ded j z)
      (copy i l j z e)
    rw [← w.prev _ (ded i l),← w.prev _ (ded j z),q]
  intro β
  have m := h.2.2 β
  rw [p.units,Gather.extra_eq] at m
  exact m


end NR15.Gate
