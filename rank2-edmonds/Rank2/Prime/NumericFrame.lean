import Rank2.Prime.Face
import Rank2.Internal.Plug

/-! Lower triangular frames for a one-site motion, regular at the origin. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

variable {m : ℕ} {K : Type} [Field K]
    {s : Support m} {t x : Fin m → K} {i j k l : Fin m}
    {a : Left m K} {b : Right m K} {C D : Mid m K} {W : Cells m K} {F G : Frames m K}
    {S : Mid m (Ext K)}
variable {f g r u v w : Fin m → K} {Z : Cells m K}

open scoped Matrix
namespace Numeric
open Rank2.Internal.Cut (src snk)
open Bridge
variable {y z : K} {T : Mid m K}

structure Safe (W : Cells m K) (k : Fin m) (y : K) : Prop where
  a : ∀ i, Pulse.A W k y i ≠ 0
  b : ∀ i, Pulse.B W k y i ≠ 0

def axes (W : Cells m K) (k : Fin m) (y : K) (i : Fin m) :=
  cell (Pulse.B W k y i) 0 (y * H W i k) (Pulse.A W k y i)⁻¹
def coords (W : Cells m K) (k : Fin m) (y : K) (i : Fin m) :=
  cell (Pulse.B W k y i)⁻¹ 0 (y * H W k i) (Pulse.A W k y i)
def raw (W : Cells m K) (k : Fin m) (y : K) (i j : Fin m) :=
  coords W k y i * Pulse.moved W k y i j * axes W k y j
def shift (W : Cells m K) (k : Fin m) (y : K) := clean (raw W k y)

theorem inv (h : Standard W) (hs : Safe W k y) (i : Fin m) :
    axes W k y i * coords W k y i = 1 := by
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp [axes,coords,cell,Matrix.mul_apply,Fin.sum_univ_two,hs.a i,hs.b i,h.swap i k]
  by_cases e : Edge W i k
  · rw [Pulse.A,Pulse.B,h.reverse (h.back e)]
    ring
  simp [not_not.mp e]

theorem left (W : Cells m K) (k : Fin m) (y : K) (i : Fin m) :
    snk * coords W k y i = Pulse.endL W k y i := by
  ext t p; fin_cases p <;>
    simp [snk,coords,Pulse.endL,cell,Pulse.A,Matrix.mul_apply,H,R]

theorem right (W : Cells m K) (k : Fin m) (y : K) (i : Fin m) :
    axes W k y i * src = Pulse.endR W k y i := by
  ext p t; fin_cases p <;>
    simp [src,axes,Pulse.endR,cell,Pulse.B,Matrix.mul_apply,H,P]

theorem model (h : Standard W) (hs : Safe W k y) :
    Pulse.Model W (shift W k y) k y 1 := by
  apply Pulse.Model.cleaner
  refine ⟨axes W k y,coords W k y,0,one_ne_zero,inv h hs,?_,left W k y,?_⟩
  · intro i
    rw [one_smul,right]
  intro i j
  rw [Pi.zero_apply,Matrix.mul_zero,add_zero]
  rfl

theorem value (h : Standard W) (hs : Safe W k y) (i j : Fin m) :
    H (shift W k y) i j = Pulse.value W k y i j := by
  rw [Pulse.hit (model h hs),one_mul]

theorem safe_zero (W : Cells m K) (k : Fin m) : Safe W k 0 :=
  ⟨fun _ => by simp [Pulse.A],fun _ => by simp [Pulse.B]⟩

theorem shift_zero (h : Standard W) (k : Fin m) : shift W k 0 = W := by
  have ha (i) : axes W k 0 i = 1 := by
    ext p q; fin_cases p <;> fin_cases q <;> simp [axes,cell,Pulse.A,Pulse.B]
  have hb (i) : coords W k 0 i = 1 := by
    ext p q; fin_cases p <;> fin_cases q <;> simp [coords,cell,Pulse.A,Pulse.B]
  have hc : raw W k 0 = W := by
    funext i j; simp [raw,ha,hb,Pulse.moved]
  rw [shift,hc,Pulse.clean_eq h]

end Numeric

end Rank2.Prime
