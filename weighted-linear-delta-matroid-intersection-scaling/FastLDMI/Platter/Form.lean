import FastLDMI.Platter.Initialize
import FastLDMI.OrderTape.Number

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Platter
open Global Global.Finder Polar Bundle Arms Arbor Scaling Small Pulse Redo
noncomputable section
set_option synthInstance.maxSize 1800
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {P : Input V K} {L A : Matrix V V K} {x : Bed V K} {X : Store V K}
    {m : V → V} {h i j : V} {H D : Finset V}
    {Y Y₀ W : Badge.Info V K} {z : V → Spoke.Cell V K}
    {N M R γ b c t n f g w a₀ : ℕ} {ε : ℝ} {useTies : Bool}
    {e : Fin b → V} {idx : V → Fin b} {v : Axis V} {l : List V}
variable {y y' : State V K} {a : Record (Fin b) K}
variable {d : Plan ε V K}
    [DecidableEq K]

abbrev View (V K : Type) := Finset V × Slots V × Matrix V V K × Cache V

def showView (m : V → V) (C H : Finset V) (y : State V K) := do
  let h ← ref y.height
  let _ ← ref m
  let _ ← ref C
  let s ← ref (Slots.mk m C h)
  let B ← ref y.table
  let w ← ref y.writers
  let q ← Pulse.join m w
  let r ← Pulse.join B q
  let t ← Pulse.join s r
  Pulse.join H t

def form (d : Plan ε V K) (mate : V → V) (X : Store V K)
    (A : Matrix V V K) (z : V → Spoke.Cell V K) (g : ℕ) := do
  let m ← ref X.m
  let C ← Pulse.mask d.axis fun _ => ref true
  let l ← Slate.children d.axis C m
  let H ← labels d g m
  let i ← OrderTape.arrays d.axis d.axis.indices (.refl _)
  let y ← seed d.axis m A z
  let u ← cycle d i mate X z H l y
  showView m C H u

def Formed (d : Plan ε V K) (P : Input V K) (X : Store V K) (L : Matrix V V K)
    (Y₀ : Badge.Info V K) (γ g : ℕ) (a : View V K) :=
  ∃ y, final P X L Y₀ γ (d.high g X.m) y ∧
    a = (d.high g X.m,Slots.mk X.m univ y.height,y.table,X.m,y.writers)

def setupFee (d : Plan ε V K) (γ f t c w : ℕ) :=
  700*(d.axis.len+1)^2+d.fee γ f t c w d.axis.len

theorem form_ok (s : Scene d M γ f t c g w P X L Y₀ z) :
    (form d P.mate X (physical P Y₀) z g).Ensures (Formed d P X L Y₀ γ g)
      (setupFee d γ f t c w) := by
  unfold form
  apply Ensures.mono
  · apply local_read
    apply Pulse.fixed (x:=univ)
    · ext i;simp [mask_val]
    · exact mask_le d.axis (n:=1) fun _ => le_rfl
    apply (Slate.children_ok _ _ _).then_do
    rintro l ⟨t,r⟩
    apply Pulse.fixed (labels_ok ..).1 (labels_ok ..).2
    apply after_time (OrderTape.arrays_time ..)
    apply (seed_ok s (d.high g X.m)).then_do
    intro y h
    apply (cycle_ok s _ t r h).then_do
    intro y h
    exact ⟨⟨y,h,rfl⟩,le_refl 31⟩
  unfold setupFee
  nlinarith only [Nat.zero_le d.axis.len,Nat.zero_le (d.axis.len^2)]

end
end FastLDMI.Platter
