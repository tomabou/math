import Rank2.Prime.Bilinear

/-! An identity for generic scalar states proves vanishing in any framing. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

variable {m : ℕ} {K : Type} [Field K]
    {s : Support m} {t x : Fin m → K} {i j k l : Fin m}
    {a : Left m K} {b : Right m K} {C D : Mid m K} {W : Cells m K} {F G : Frames m K}
    {S : Mid m (Ext K)}

abbrev Lift (W : Cells m K) := Pulse.lift (liftHom m K) W
abbrev Symbol (m : ℕ) (K : Type) [Field K] := disp (Support.all m) (0 : Fin m → K)

def Sound (W : Cells m K) : Prop :=
  ∀ ⦃a : Left m K⦄ ⦃C : Mid m K⦄ ⦃b : Right m K⦄ ⦃F G : Frames m K⦄,
    Framed a b (Support.all m) F G → cells F C G = W → Vanishes a C b (Support.all m) 0

structure Fits (W : Cells m K) (x v y : Fin m → K) : Prop where
  fst : ∀ i, v i = x i * (1 + ∑ j, (P W i j * v j + Q W i j * y j))
  snd : Bilinear.Forced W x v y

theorem Symbol.origin (i : Fin m) : Internal.At (0 : Fin m → K) (Symbol m K i) 0 := by
  refine ⟨1,variableAt (Support.all m) 0 i, map_one _,by simp [Symbol,disp],?_⟩
  simp [variableAt,Support.all]

theorem Symbol.ne (i : Fin m) (y : K) : 1 - Symbol m K i * liftHom m K y ≠ 0 := by
  apply ((Internal.At.one 0).sub ((Symbol.origin i).mul (Internal.At.const 0 y))).ne_zero
  simp

theorem Symbol.ne_add (i : Fin m) (y : K) : 1 + Symbol m K i * liftHom m K y ≠ 0 := by
  simpa [sub_eq_add_neg] using Symbol.ne i (-y)

theorem sound_of_fits (h : ∀ v y, Fits (Lift W) (Symbol m K) v y → ∑ i, y i = 0) :
    Sound W := by
  intro a C b F G hf he
  let f := liftHom m K
  have hf' := hf.map f
  have hr := of_regular (disp_regular C (Support.all m) 0)
  have hx := disp_supported (Support.all m) (0 : Fin m → K)
  let u := state (mapFrames f G) (res (C.map f) (scales (Symbol m K)) * b.map f)
  have hu : Fits (Lift W) (Symbol m K) (fun i => u i 0 ()) (fun i => u i 1 ()) := by
    rw [←he,Lift,←Pulse.lift_cells]
    refine ⟨fun i => ?_,fun i => ?_⟩
    · exact hf'.state_eq hr hx i 0
    · simpa only [show (1:Fin 2) ≠ 0 by decide,ite_false,zero_add] using! hf'.state_eq hr hx i 1
  rw [Vanishes,←scales_disp,Matrix.mul_assoc]
  ext i j
  cases i; cases j
  exact (hf'.scalar_output (On.solve hr hx _)).trans (h _ _ hu)

end Rank2.Prime
