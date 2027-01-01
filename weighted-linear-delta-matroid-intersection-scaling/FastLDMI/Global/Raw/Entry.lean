import FastLDMI.Global.Raw.Storage

/-! # Projection of the sign and carry code -/

open Matrix Finset LDMI LDMI.Check Sum
namespace FastLDMI.Global.Raw
open Scaling Numeric Numeric.Entry Numeric.Entry.Code Numeric.Dispatch Numeric.Dynamic
  Polar Arbor Tier Tier.Panel Tier.Service Distance Gliding.Numeral Tier.Emit Envelope
  Reduction.Physical
noncomputable section

set_option synthInstance.maxSize 2300
variable {t m i n u p k j D N U Q f α β γ x₁ x₂ : ℕ}
    {I K X Y : Type} {E : Engine t m I K X} {G : Engine t m I K Y}
    {out : X → Y} {safe : X → Prop}
    {x y z v : Node t m X} {B : HeapTree t m} {h : X} {c a : Clock}
    {r : Route m} {b : Bool} {o : Option ℕ}
    {P : Numeric.Mask m} {d : Fin m → ℕ} {l : Zone} {cmd : Request (Fin t) (Fin m)}

variable [Field K] {Z : ChartEngine m i K X} {J : ChartEngine m i K Y}
    {R : StorageOps m i K X} {S : StorageOps m i K Y}
    {C : Dynamic.Cache (width m i) m X}
    {A : Mat (Axes (Fin (width m i)) (Fin i)) K} {cost : Fin i → ℤ} {pos : 0 < m}
    {r₀ q₀ : ChartNode m i X}

variable {a₀ : Arg (Code.First.M i K) i} {ans old : Answer i (ChartNode m i X)}


def result (out : X → Y) (z : Answer i (ChartNode m i X)) : Answer i (ChartNode m i Y) :=
  (z.1,lower out z.2)

abbrev program (R : StorageOps m i K X) (E : ChartEngine m i K X) (h : 0 < m) :=
  (R.entries h).program E

abbrev guarded (R : StorageOps m i K X) (E : ChartEngine m i K X) (h : 0 < m) :=
  program (ensure R E) (restrict E) h

namespace Mounts
variable (w : Mounts R S Z J out)
include w

theorem finish (s : Guard Z r₀.raw)
    (h : ((ensure R Z).entries pos).finish (restrict Z) r₀ ans n) :
    (S.entries pos).finish J (lower out r₀) (result out ans) n := by
  obtain ⟨y,_,_,⟨a,d,rfl⟩,⟨p,_,_,⟨bits,_,r,rfl,rfl⟩,⟨rfl,rfl⟩,rfl⟩,rfl⟩ := h
  have e := (w.ops.digit s d).1
  cases r with
  | run b =>
    refine ⟨_,_,_,⟨a,e,rfl⟩,⟨_,_,_,⟨_,_,.run (w.read b),rfl,rfl⟩,⟨rfl,rfl⟩,rfl⟩,rfl⟩

theorem first (r : (guarded R Z pos).first a₀ ans n) :
    (program S J pos).first a₀ (result out ans) n := by
  obtain ⟨_,_,_,e,k,rfl⟩ := r
  cases e with
  | run a =>
    exact ⟨_,_,_,.run (w.mount a.1),w.finish a.2 k,rfl⟩

theorem next (r : (guarded R Z pos).next (a₀,old) ans n) :
    (program S J pos).next (a₀,result out old) (result out ans) n := by
  obtain ⟨_,_,_,e,k,rfl⟩ := r
  cases e with
  | run read a =>
    exact ⟨_,_,_,.run (w.extract read) (w.mount a.1),w.finish a.2 k,rfl⟩

end Mounts

end
end FastLDMI.Global.Raw
