import NR53.LadPass

/-! Physical representation of a stack with different index types
at each layer. Orders, addresses and types are proof parameters, never
extra inputs to the arithmetic program. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ladder
open UMP.Root UMP.Root.UnitStep UMP.Root.UnitStep.Stack
variable {F V : Type} [Field F] [DecidableEq F]

structure Scheme (V : Type) where
  R : ℕ → Type
  dec : ∀ k, DecidableEq (R k)
  fin : ∀ k, Fintype (R k)
  low : ∀ k, R k → V
  high : ∀ k, R (k+1) → V
  order : ∀ k, List (R k)
  addr : ∀ k, R k → ℕ
  list : ∀ k, Listing (addr k) (order k)

attribute [instance] Scheme.dec Scheme.fin

namespace Scheme
variable {D : Scheme V} {k m b t : ℕ} {y z : Rack F}

abbrev stack (D : Scheme V) (F : Type) [Field F] [DecidableEq F] :=
  Tower.build F D.R D.low D.high D.order

def width (D : Scheme V) (k : ℕ) := (D.order k).length

theorem count (D : Scheme V) (k : ℕ) : Fintype.card (D.R k) = D.width k :=
  (D.list k).count

def colors (D : Scheme V) (F : Type) [Field F] [DecidableEq F] :
    (k : ℕ) → Marks → (D.stack F k).S → Prop
  | 0 => sourceMark
  | k+1 => MarksOK k (D.addr k) (colors D F k)

def picks (D : Scheme V) (F : Type) [Field F] [DecidableEq F] :
    (k : ℕ) → (D.stack F k).T → Picks
  | 0 => sourceTrail
  | k+1 => trail k (D.addr k) (picks D F k)

theorem stable (D : Scheme V) (k : ℕ) : Stable k (D.colors F k) := by
  induction k with
  | zero => exact stable_zero
  | succ k ih => exact ih.next _

structure Level (D : Scheme V) (k t : ℕ) (y : Rack F)
    (A : D.R (k+1) → D.R k → F) : Prop where
  reads : Holds (y.1 k) (D.width k) (D.addr k) (D.addr (k+1)) A
  dir : (y.1 k).2.1 = turn (D.width k) (D.width (k+1))
  pending : (y.1 k).2.2.1 = 2*t
  cursors : y.2 k = heads (y.1 k) (D.width k) (D.width (k+1))

def Top (D : Scheme V) (k : ℕ) (y : Rack F) (a : D.R k → Bool) :=
  (y.1 k).1.1 = D.width k ∧ Live (y.1 k) (D.addr k) a

def Shown (D : Scheme V) (t : ℕ) (y : Rack F) :
    (k : ℕ) → (D.stack F k).M → Prop
  | 0 => D.Top 0 y
  | k+1 => fun x =>
    D.Shown t y k x.2 ∧ D.Level k t y x.1 ∧
    D.Top (k+1) y (((D.stack F (k+1)).d.snap x).active)

variable {x : (D.stack F k).M}

theorem Shown.last (h : D.Shown t y k x) :
    D.Top k y (((D.stack F k).d.snap x).active) := by
  cases k with
  | zero => exact h
  | succ k => exact (show _ ∧ _ ∧ _ from h).2.2

theorem Shown.serves (h : D.Shown t y k x) (ht : t ≤ b) :
    Serves k y.1 (D.addr k) ((D.stack F k).d.snap x) (D.colors F k) (D.picks F k)
      (20*(2*b+1)) := by
  induction k with
  | zero => exact base h.last.2 (D.list 0).inj _
  | succ k ih =>
    rw [Shown] at h
    exact (ih h.1).rise (D.stable k) (D.list k) h.2.1.reads h.1.last.2
      (h.2.1.pending.le.trans (Nat.mul_le_mul_left _ ht))

def Same (k : ℕ) (u v : Rack F) :=
  (u.1 k).1 = (v.1 k).1 ∧ ∀ i < k, u.1 i = v.1 i ∧ u.2 i = v.2 i

theorem Shown.update (h : D.Shown t y k x) (eq : Same k y z) :
    D.Shown t z k x := by
  induction k with
  | zero =>
    change D.Top 0 z x
    have v := h.last
    refine ⟨by rw [← eq.1];exact v.1,fun i => ?_⟩
    rw [← eq.1];exact v.2 i
  | succ k ih =>
    rw [Shown] at h ⊢
    obtain ⟨a,c⟩ := eq.2 k (by omega)
    refine ⟨ih h.1 ⟨by rw [a],fun i hi => eq.2 i (by omega)⟩,?_,
      by rw [Top,← eq.1];exact ⟨h.2.2.1,fun i => by rw [← eq.1];exact h.2.2.2 i⟩⟩
    have u := h.2.1
    exact ⟨by rw [← a];exact u.reads,by rw [← a];exact u.dir,
      by rw [← a];exact u.pending,by rw [← a,← c];exact u.cursors⟩

end Scheme
end NR53.Ladder
