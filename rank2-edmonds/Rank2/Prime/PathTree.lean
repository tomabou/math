import Rank2.Prime.SquareFace

/-! Testing one rectangle for each ordered pair of spanning-tree edges suffices to reconstruct the entire fourth entry. -/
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
variable {p q : Fin m → Fin m}

structure Planted (W : Cells m K) (o : Fin m) (τ : Fin m → Fin m) (μ : Fin m → ℕ) : Prop where
  step : ∀ i, i ≠ o → μ (τ i) < μ i ∧ Edge W i (τ i)

def cover (τ : Fin m → Fin m) (i j : Fin m) : Set (Fin m) := {i,j,τ i,τ j}
def Plates (W : Cells m K) (p τ : Fin m → Fin m) := ∀ i j, Face W p (cover τ i j)

variable {o : Fin m} {τ : Fin m → Fin m} {μ : Fin m → ℕ}

namespace Planted
variable (h : Planted W o τ μ)
include h

theorem rise {P : Fin m → Prop} (h₀ : P o)
    (hs : ∀ i, i ≠ o → P (τ i) → P i) (i) : P i := by
  induction i using (measure μ).wf.induction with
  | h i ih =>
    by_cases he : i = o
    · exact he ▸ h₀
    exact hs i he (ih _ (h.step i he).1)

theorem potential (d : Fin m → Fin m → K)
    (hd : ∀ i, d i i = 0)
    (he : ∀ i j, i ≠ o → j ≠ o → d i j - d i (τ j) = d (τ i) j - d (τ i) (τ j)) :
    ∀ i j, d i j = d o j - d o i := by
  have hh (i j : Fin m) (hj : j ≠ o) : d i j - d i (τ j) = d o j - d o (τ j) := by
    exact h.rise (P := fun i => d i j - d i (τ j) = d o j - d o (τ j))
      rfl (fun i hi ih => (he i j hi hj).trans ih) i
  have hf (i j : Fin m) : d i j = d i o + d o j := by
    apply h.rise (P := fun j => d i j = d i o + d o j) _ _ j
    · simp [hd]
    intro j hj ih
    linear_combination hh i j hj + ih
  intro i j
  linear_combination hf i j - hf i i + hd i

theorem sound (hw : Standard W) (hg : Naji.Prime (Edge W)) (hb : ¬Balanced W)
    (ht : Full W ∨ Half W) (ha : ∀ i, Far W i (p i)) (hz : Shadow W)
    (hs : Plates W p τ) : Sound W := by
  obtain ⟨Z,hz,hs',hm⟩ := hz
  have hr : Pulse.Rigid Z :=
    ⟨hs'.silent hz,by rw [←hm.edges]; exact hg,by rw [Balanced,←hm.d]; exact hb⟩
  have hc (i j : Fin m) : Compare W Z p (cover τ i j) :=
    ⟨hs i j,face hr (by rw [←hm.far]; exact ha),hw,hz,hm⟩
  have he (i j : Fin m) (hi : i ≠ o) (hj : j ≠ o) :
      deltaQ W Z i j - deltaQ W Z i (τ j) = deltaQ W Z (τ i) j - deltaQ W Z (τ i) (τ j) :=
    (hc i j).box ht (by simp [cover]) (by simp [cover]) (by simp [cover]) (by simp [cover])
      (h.step i hi).2 (hw.back (h.step j hj).2)
  have hd := h.potential (deltaQ W Z) (Match.diag hw hz) he
  have hmatch : Match W (turn Z 0 (deltaQ W Z o) 0) := by
    constructor
    · funext i j
      simp [hm.p,turn_P]
    · exact hm.h
    rw [hz.turn_gap,hm.d]
  have hh : W = turn Z 0 (deltaQ W Z o) 0 := by
    apply hmatch.equal
    intro i j
    simp only [turn_Q,Pi.zero_apply,mul_zero,zero_mul,sub_zero,add_zero]
    exact sub_eq_iff_eq_add.mp (hd i j) |>.trans (by ring)
  rw [hh]
  exact hs'.changed ..

end Planted

end Rank2.Prime
