import Rank2.Assembly.Compose
import Rank2.Meso.Part
import Rank2.Meso.Depot
import Rank2.Meso.ShiftBridge

/-! One polynomial for the entry reads, panel products, and displacement factors. It can be applied at both the storage height and the exact current table height. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Meso
open Matrix Run Code Pencil Polynomial

open Forest Internal Transfer Forest.Stripe Forest.Circuit

namespace Delay

variable {m n p a b d s t w H h h₀ c : ℕ} {K : Type} [Field K] [DecidableEq K]
    {g : Gauge K} {L : Matrix (Fin n) (Line m) K} {C S : Mid m K}
    {R : EntryTable m p K} {v u : Probe p K} {x y : Fin m → K}
    {σ : Fin s ↪ Fin m} {ε D : ℝ} {P : ℕ[X]}
    {A : Held m n p a K} {F : Change m n p s K}

def total (c : ℕ) (Z : ℕ[X]) (m H h : ℕ) :=
  entryH (width m) h + striped m H h + partH m c h + moveH Z m h

theorem height_bound (c : ℕ) (Z : ℕ[X]) :
    ∃ P : ℕ[X], ∀ m H h, total c Z m H h ≤ P.eval (h+H+m) := by
  let L := fun a : ℕ × ℕ × ℕ => a.1+a.2.1+a.2.2
  have hh : Poly L Prod.fst := Poly.basic (by intro x;dsimp [L];omega)
  have hH : Poly L (fun a => a.2.1) := Poly.basic (by intro x;dsimp [L];omega)
  have hm : Poly L (fun a => a.2.2) := Poly.basic (by intro x;dsimp [L];omega)
  have h₁ := Poly.const L 1
  have h₂ := Poly.const L 2
  have h₃ := Poly.const L 3
  have hM := h₁.add hm
  have hR := (Poly.const L 8).mul hM
  have hE := ((hh.add (((h₂.mul hM).mul (((hh.add hh).add h₂).add h₃)).add h₂))).add h₃
  have hS := (hh.add (hR.product ((hH.add hR).add h₁) hh hh)).add h₃
  have hF := (((Poly.const L c).mul ((Poly.const L 9).mul hM)).add
    ((Poly.const L 11).mul hM)).add h₁
  have hP := (hh.add (hR.product hF hh hh)).add h₃
  have hX := (hh.add hh).add h₃
  have hZ := hX.add (Poly.eval Z (hX.add hm))
  obtain ⟨P,hp⟩ := ((hE.add hS).add hP).add hZ
  exact ⟨P,fun m H h => hp (h,H,m)⟩

structure Space (c : ℕ) (Z P : ℕ[X]) : Prop where
  entry : ∀ m H h a, a ≤ width m → entryH a h + striped m H h ≤ P.eval (h+H+m)
  total : ∀ m H h, striped m H h + moveH Z m h ≤ P.eval (h+H+m)
  part : ∀ m H h, partH m c h ≤ P.eval (h+H+m)

theorem space (c : ℕ) (Z : ℕ[X]) : ∃ P : ℕ[X], Space c Z P := by
  obtain ⟨P,hP⟩ := height_bound c Z
  refine ⟨P,?_,?_,?_⟩
  · intro m H h a ha
    have ht : entryH a h ≤ entryH (width m) h := by unfold entryH;gcongr
    exact le_trans (by unfold total; omega) (hP m H h)
  · exact fun m H h => le_trans (by unfold total; omega) (hP m H h)
  · exact fun m H h => le_trans (by unfold total; omega) (hP m H h)

end Delay
end Rank2.Meso
