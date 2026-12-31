import Rank2.Forest.ExposureShield

/-! A subchart keeps the scalar corner and may repeat
coordinates. One-coordinate updates commute with extraction
even in the presence of repetitions. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Expose.Play
open Internal Internal.Cut
open Rank2.Prime (Edge H)
open scoped Classical

variable {m i j n d f : ℕ} {K : Type} [Field K]
    {x y u v r t k l w : Fin m} {W Z : Cells m K}
    {X Y : Set (Fin m)}

open Pencil Transfer
open Internal.Bridge (spike)
open Internal.Bundle (subL subB subR)
variable {G : Roads m} {a a₀ : Left m K} {b b₀ : Right m K} {C C₀ R : Mid m K}

variable {p : ℕ} {M N D : Surface m K} {ι : Fin n → Fin m} {κ : Fin p → Fin n}
    {q : Fin n} {s : K}

def lift (ι : Fin n → Fin m) (a : Ax n) : Ax m := a.map (Bundle.atLine ι)

def window (M : Surface m K) (ι : Fin n → Fin m) : Surface n K :=
  M.submatrix (lift ι) (lift ι)

def normal (M : Surface m K) := Rect.normal M.lhs M.mid M.rhs

def Tiny (M : Surface m K) := Vanishes M.lhs M.mid M.rhs (Support.all m) 0
def Live (M : Surface m K) := Active M.lhs M.rhs (Support.all m)
def Safe (G : Roads m) (M : Surface m K) := Shield G M.lhs M.mid M.rhs

def Retains (M N : Surface m K) := Keeps M.lhs M.mid M.rhs N.lhs N.mid N.rhs

def signature (M : Surface m K) (s : Slot m) := Slot.read M.lhs M.mid M.rhs s

omit [Field K] in
theorem window_shape (M : Surface m K) :
    Surface.shape M.out M.lhs M.mid M.rhs = M := by
  ext i j; cases i <;> cases j <;> rfl

omit [Field K] in
theorem window_window (M : Surface m K) (ι : Fin n → Fin m) (κ : Fin p → Fin n) :
    window (window M ι) κ = window M (ι ∘ κ) := by
  ext i j; cases i <;> cases j <;> rfl

theorem normal_window (M : Surface m K) (σ : Fin 6 → Fin m) :
    normal (window M σ) = part (normal M) σ := rfl

theorem Live.window (ha : Live M) (ι : Fin n → Fin m) : Live (Play.window M ι) :=
  fun i _ => ha (ι i) rfl

theorem Tiny.good (h : Tiny M) (ha : Live M) : Good (normal M) :=
  Base.silent ⟨h,ha⟩

theorem window_update (M : Surface m K) (ι : Fin n → Fin m) (q : Fin n) (t : K) :
    window (M.update (ι q) t) ι = (window M ι).update q t := rfl

theorem window_reg (M : Surface m K) (ι : Fin n → Fin m) (q : Fin n) (t : K) :
    regular (window M ι).mid (scales (spike q t)) ↔
      regular M.mid (scales (spike (ι q) t)) := by
  rw [Site.regular_iff,Site.regular_iff]; rfl

theorem update_eq (hr : Resolves M.mid (scales (spike k s)) R) :
    M.update k s = Surface.shape (M.out + (M.lhs*R*M.rhs) () ())
      (moveL M.mid R M.lhs) (advance M.mid R) (moveR M.mid R M.rhs) :=
  (congrArg (fun N => Surface.update N k s) (window_shape M).symm).trans
    (Surface.update_eq hr _ _ _)

theorem Tiny.update (h : Tiny M) (hr : regular M.mid (scales (spike k s))) :
    Tiny (M.update k s) := by
  have hh := of_regular hr
  rw [update_eq hh]
  exact Vanishes.shift h le_rfl (Plain.global _) hh 0

theorem Tiny.zero (h : Tiny (window M ι))
    (hr : Resolves M.mid (scales (spike (ι q) s)) R) : M.lhs*R*M.rhs = 0 := by
  have h₁ := (window_reg M ι q s).mpr hr.regular
  have h₂ := of_regular h₁
  have h₃ := Vanishes.atPoint h _ (Plain.global _) h₂
  have hh := congrArg Surface.out (window_update M ι q s)
  rw [update_eq hr,update_eq h₂,h₃] at hh
  have hc : M.out + (M.lhs*R*M.rhs) () () = M.out + 0 := hh
  ext i j; cases i; cases j
  exact add_left_cancel hc

theorem Retains.refl (M : Surface m K) : Retains M M := fun _ e => e
theorem Retains.trans (h : Retains D M) (h' : Retains M N) : Retains D N :=
  fun _ e => h' (h e)

end Rank2.Expose.Play

