import Rank2.Internal.Retain

/-! Keeping selected entries open, with the new absolute coordinate
as the parameter. For the local existence argument we set u=0, h=1. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star
open Transfer Pencil
open Bridge (spike)

variable {m : ℕ} {K : Type} [Field K] [DecidableEq K] {W Z : Cells m K}
    {A C S : Mid m K} {i j p q k r : Fin m} {u t h : K} {σ : Fin 5 → Fin m}

def select5 (W : Cells m K) (σ : Fin 5 → Fin m) : Cells 5 K := fun i j => W (σ i) (σ j)

def places (r i j p q : Fin m) : Fin 5 → Fin m := ![r,i,j,p,q]

def chart (A : Mid m K) (k : Fin m) (σ : Fin 5 → Fin m) (u h : K) : Flash.Data K :=
  Flash.data u (gain A k (σ 0)*h) (h*bias A (σ 0)) (select5 (face A k) σ)

def Saved (A : Mid m K) (k : Fin m) (σ : Fin 5 → Fin m) (u h t : K) : Prop :=
  Flash.Kept (chart A k σ u h) u t

theorem saving (A : Mid m K) (k : Fin m) (σ : Fin 5 → Fin m) (u h : K) :
    Guard (Saved A k σ u h) Flash.nTests := Flash.guard _ _

omit [DecidableEq K] in
theorem amount (A : Mid m K) (k r : Fin m) (u h t : K) :
    Flash.lval u (gain A k r * h) (h * bias A r) t = liftAmt A k r (h * (t-u)) := by
  rw [Flash.lval,liftAmt,ratio,← mul_div_assoc,mul_assoc (gain A k r),
    mul_right_comm h (bias A r) (t-u)]

theorem Saved.live (he : Saved A k σ u h t) (hr : Aligned A k (σ 0))
    (hs : Resolves A (scales (spike (σ 0) (h*(t-u)))) S)
    (l : Fin 5) (hi : Live A k (σ l)) : Live (advance A S) k (σ l) := by
  unfold Saved chart at he
  constructor
  · have hd := he.inc l
    rw [amount] at hd
    rw [hr.into hi hs,Matrix.det_mul]
    exact mul_ne_zero hi.d hd
  · have hd := he.out l
    rw [amount] at hd
    rw [hr.outof hi hs,Matrix.det_mul]
    exact mul_ne_zero hd hi.e

theorem Saved.retain (he : Saved A k σ u h t) (hr : Aligned A k (σ 0))
    (hs : Resolves A (scales (spike (σ 0) (h*(t-u)))) S)
    (hl : ∀ l, Live A k (σ l)) :
    Retain (face A k) (face (advance A S) k) (σ 1) (σ 2) (σ 3) (σ 4) := by
  have hg (l : Fin 5) := he.live hr hs l (hl l)
  unfold Saved chart at he
  have h := he.retain (B := select5 (face (advance A S) k) σ) (fun a b => by
    rw [amount]
    exact hr.step (hl a) (hl b) hs (hg a) (hg b))
  exact ⟨h.pure,h.reverse,h.same,h.spectrum⟩

theorem Saved.first (he : Saved A k (places r i j p q) u h t) (hr : Aligned A k r)
    (hs : Resolves A (scales (spike r (h*(t-u)))) S) (hi : Live A k i) :
    Live (advance A S) k i := he.live hr hs 1 hi

theorem Saved.transfer (he : Saved A k (places r i j p q) u h t) (hr : Aligned A k r)
    (hs : Resolves A (scales (spike r (h*(t-u)))) S)
    (hi : Live A k i) (hj : Live A k j) (hp : Live A k p) (hq : Live A k q) :
    Retain (face A k) (face (advance A S) k) i j p q := by
  apply he.retain hr hs
  intro l
  fin_cases l
  · exact hr.toLive
  · exact hi
  · exact hj
  · exact hp
  · exact hq

end Rank2.Internal.Star
