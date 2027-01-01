import FastLDMI.Global.Raw.Access

/-! # The existing storage certificate also certifies the strengthened induction -/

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
    {w : Window} {r : Route m} {b : Bool} {o : Option ℕ}
    {P : Numeric.Mask m} {d : Fin m → ℕ} {l : Zone} {cmd : Request (Fin t) (Fin m)}

variable [Field K] {Z : ChartEngine m i K X} {J : ChartEngine m i K Y}
    {R : StorageOps m i K X} {S : StorageOps m i K Y}
    {C : Dynamic.Cache (width m i) m X}
    {A : Mat (Axes (Fin (width m i)) (Fin i)) K} {cost : Fin i → ℤ} {pos : 0 < m}
    {r₀ q₀ : ChartNode m i X}


theorem finished (e : (restrict Z).FinishedDigit A cost r₀) : Z.FinishedDigit A cost r₀ :=
  ⟨restore_norm e.normal,e.done,e.marks,e.minimum⟩

def ensure (R : StorageOps m i K X) (E : ChartEngine m i K X) : StorageOps m i K X :=
  { R with mount := fun x v p => R.mount x v p ∧ Guard E v }

theorem licensed (w : R.Licensed Z C u α p β γ) :
    (ensure R Z).Licensed (restrict Z) C u α p β γ where
  det := ⟨fun a b => w.det.mount a.1 b.1,w.det.forest,w.det.read⟩
  engine := single w.engine
  dimensions := dims w.dimensions
  mount := by
    intro B b F g cert ok
    obtain ⟨x,⟨t,l,k⟩,view,good,clr,zero,calls⟩ := w.mount cert ok
    exact ⟨x,⟨t,⟨l,_,good⟩,k⟩,view,good,clr,zero,access calls⟩
  forest := fun d => w.forest (finished d)
  read := fun d => w.read (finished d)

/-- Mapping one kernel of operations to another. The mount, table
extraction and final mask extraction all run on physical storage. -/
structure Mounts (R : StorageOps m i K X) (S : StorageOps m i K Y)
    (E : ChartEngine m i K X) (G : ChartEngine m i K Y)
    (out : X → Y) : Prop where
  ops : Maps (restrict E) G out (Guard E)
  mount : ∀ {a x n}, R.mount a x n → S.mount a (out x) n
  extract : ∀ {x r n}, R.forest x r n → S.forest (out x) r n
  read : ∀ {x s n}, R.read x s n → S.read (out x) s n

theorem original (R : StorageOps m i K X) (E : ChartEngine m i K X) :
    Mounts R R E E id :=
  ⟨forget E,id,id,id⟩

end
end FastLDMI.Global.Raw
