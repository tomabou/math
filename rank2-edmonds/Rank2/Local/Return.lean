import Rank2.Union.Basis

/-! Undo a numerical displacement at the level of the complete test
matrix. The constant term is recovered by a shift back to zero. -/

set_option autoImplicit false
noncomputable section
namespace Rank2.Local
open Matrix Transfer Pencil Reach Run Polynomial
open Internal (Supported Mid)
variable {m d w : ℕ} {K I J : Type} [Field K]
variable {F : Type} [Field F] {A : Matrix I (Line m) K} {B : Mid m K} {D : Matrix (Line m) J K}
    {x y : Fin m → K} {P Q S U : Finset (Fin m)} {i j : Fin m}
    {v u a b : Line m → K} {e r : Line m} {c : K} {n k p q : ℕ}
local notation "T" => Line m

open Internal
variable {Z Y W : Mid m K}

theorem scales_back (x : Fin m → K) : scales x + scales (-x) = 0 := by
  rw [← scales_add,add_neg_cancel,scal_zero]

theorem silent_return (hx : Resolves B (scales x) Z) :
    Silent (moveL B Z A) (advance B Z) (moveR B Z D) ↔ Silent A B D := by
  constructor
  · intro ha
    have hr : regular (advance B Z) (scales (-x)) :=
      after_regular hx (by rw [scales_back]; simp [regular])
    have he := of_regular hr
    have hm := hx.compose he
    rw [scales_back] at hm
    have hu := hm.res_eq
    have hc := move_transfer B Z (res (advance B Z) (scales (-x))) A D
    rw [← hu,ha.onPoint hr,res,Matrix.zero_mul,Matrix.mul_zero,Matrix.zero_mul,add_zero] at hc
    have h₀ : A*Z*D = 0 := hc.symm
    unfold Silent
    dsimp only
    ext i j
    rw [← get_transfer]
    have h₁ : getL A i * Z * getR D j = 0 := by
      ext ⟨⟩ ⟨⟩
      rw [get_transfer,h₀]; rfl
    have h₂ : Vanishes (moveL B Z (getL A i)) (advance B Z)
        (moveR B Z (getR D j)) (Support.all m) 0 := by
      have eq₁ : moveL B Z (getL A i) = getL (moveL B Z A) i := by
        ext u l; simp [moveL,Matrix.mul_apply,getL]
      have eq₂ : moveR B Z (getR D j) = getR (moveR B Z D) j := by
        ext l u; simp [moveR,Matrix.mul_apply,getR]
      rw [eq₁,eq₂]
      exact ha.entry i j
    have h₃ := vanishes_of_shift (by simp [Supported,Support.all]) hx h₁ h₂
    rw [Vanishes,generic_zero] at h₃
    exact congrArg (fun M : Matrix Unit Unit _ => M () ()) h₃
  · intro ha
    let f := liftHom m K
    let y := vars m K
    have hz := resolves_map hx f
    rw [scales_map] at hz
    have ht := of_regular (good (advance B Z))
    rw [advance_map] at ht
    have hj := hz.compose ht
    rw [← scales_add] at hj
    have hh := ha.test _ _ hj
    rw [move_transfer,ha.test _ _ hz,zero_add] at hh
    unfold Silent
    dsimp only
    rw [advance_map]
    simp only [moveL,moveR,Matrix.map_add _ (map_add _),Matrix.map_mul]
    exact hh

theorem test_return (hx : Resolves B (scales x) Z)
    (ht : TestMatrix (advance B Z) (moveR B Z D) Y) :
    TestMatrix B D ((1+Z*B)*Y) := by
  intro H L
  rw [← silent_return hx,← ht H,← Matrix.mul_assoc,Matrix.mul_add,Matrix.mul_one,
    ← Matrix.mul_assoc,moveL]

open Elim

theorem from_kernel (ht : TestMatrix B D Y) (hp : Pivot Y n W) :
    Presents (Quiet B D) (1-Y*W) := by
  have hh : (1-Y*W)*Y = 0 := by rw [Matrix.sub_mul,Matrix.one_mul,hp.exact,sub_self]
  intro t
  constructor
  · intro H i
    exact H _ ((quiet_iff _).mp ((ht _ _).mp hh) i)
  · intro he v hv
    have hz : replicateRow Unit v * Y = 0 := (ht _ _).mpr hv
    have hr : v ᵥ* (1-Y*W) = v := by
      have hv' : replicateRow Unit v * (1-Y*W) = replicateRow Unit v := by
        rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,hz,Matrix.zero_mul,sub_zero]
      exact congrArg (fun M : Matrix Unit T K => M.row ()) hv'
    rw [← hr,Eqn.Holds,vecMul_eq_sum,Finset.sum_apply,Finset.sum_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_left_comm]
    exact congrArg (v i * ·) (he i)
end Rank2.Local
