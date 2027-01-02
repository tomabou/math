import NR15.Flag.TorchPage
import NR15.Flag.TorchProbe
/-! Compatibility of one page with its chronological real-axis surface.
Early-entrance rows and inherited rows use the same operation. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Torch
open NR53 NR53.Front NR53.Phys NR53.Phys.Bands Finset Module
open NR15.Run NR15.Tier NR15.Flag.Numerical
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ} {c : Bool}
    {i j k l n m o p t r h : ℕ} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}

open NR15.Flag.Ordered Ordered.Pale
open Fold.Wave

open NR53.Skew NR53.Skew.Hubs
variable {x : Cabinet F} {s : Fin N → ℤ} {E : Pullback F N}
    {u v : ℕ} {j₀ i₀ : Fin N} {P : Page F} {S : Finset (Fin N)}
    {α : Fin N → ℕ} {ξ : Mem ℕ} {V : Mem F} {φ : Dual F (Fin N → F)}

structure Gauge (x : Cabinet F) (s : Fin N → ℤ) (E : Pullback F N)
    (P : Page F) (S : Finset (Fin N)) (j : Fin N) (u v : ℕ) (α : Fin N → ℕ) : Prop where
  names : Fold.Names (seats P) S
  pin : j ∈ S
  center : pivot P = j.val
  depth : dst P = u
  origin : src P = v
  whereAt : ∀ i ∈ S, gate P i.val = α i
  wage : Slip.wage P.1.1 = Slice.wage x
  value : ∀ i ∈ S, charge P i.val = shear x u (α i) i
  step : ∀ i ∈ S, Travel x s E u (α i) j i

def Trace (E : Pullback F N) (S : Finset (Fin N)) (α : Fin N → ℕ)
    (φ : Dual F (Fin N → F)) (V : Mem F) :=
  ∀ i ∈ S, V i.val = φ (E (α i) (axis F i))

namespace Gauge
variable (g : Gauge x s E P S j₀ u v α)
include g

theorem start_row (p : ∀ z, φ (E u z) = z j₀) :
    Trace E S (fun _ => u) φ (start P) := by
  intro i _
  rw [start,g.center,p]
  by_cases c : i = j₀
  · subst i
    rw [store_same]
    simp [axis]
  rw [store_other _ _ (mt Fin.ext c)]
  simp [axis,Ne.symm c]

theorem down_row (a : Trace E S (fun _ => u) φ V) :
    Trace E S α φ (down (P,V)) := by
  intro i m
  have e := emit_on g.names (dest:=id) Fin.val_injective m
    (g:=downAt (P,V)) (b:=fun _ => 0)
  change down (P,V) i.val = downAt (P,V) i.val at e
  rw [e,downAt]
  change V i.val + charge P i.val * V (pivot P) = _
  rw [g.value _ m,g.center,a i m,a _ g.pin,Flood.descend (g.step _ m)]

theorem rise_eq : rise P = wageOn N x u j₀ := by rw [rise,g.depth,g.center,g.wage];rfl
theorem base_eq : base P = wageOn N x v j₀ := by rw [base,g.origin,g.center,g.wage];rfl

theorem band_eq (r : ℤ) :
    band P r = (wageOn N x v j₀+r,cap x u v j₀+r) := by
  rw [band,g.rise_eq,g.base_eq,cap]

theorem bill_at (h : Function.Injective (fun i : Fin N => ξ i.val)) (m : i₀ ∈ S) :
    bill ((P,ξ),V) (ξ i₀.val) =
      if i₀ = j₀ then 0 else if wageOn N x (α i₀) i₀ ≤ cap x u (α i₀) j₀ then
        (if fresh P i₀.val then shear x u (α i₀) i₀ else V (ξ i₀.val))
      else 0 := by
  rw [bill,emit_on g.names h m,billAt]
  simp only [each,low,g.rise_eq,g.center,g.whereAt _ m,g.wage,g.value _ m,wageOn,cap,
    Fin.val_inj]
  congr 3 <;> first | apply Subsingleton.elim | rfl

theorem bill_off (h : Function.Injective (fun i : Fin N => ξ i.val)) (m : i₀ ∉ S) :
    bill ((P,ξ),V) (ξ i₀.val) = 0 := emit_off g.names h m

end Gauge
end NR15.Flag.Aux.Torch
