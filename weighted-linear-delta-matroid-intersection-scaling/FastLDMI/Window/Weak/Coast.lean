import FastLDMI.Window.Weak.District

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Motion Tier
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {n m b κ : ℕ} {θ c : ℤ} {x y : Store V K} {P : Book V K} {Y : Bin V K}
  {L M : Polar.Change V K} {t : Finset V} {g : V → V} {A : Matrix V V K}

namespace Weak
open Patch Conform Tier.Sectional Total
variable {z : Store V K} {i j h : V} {W : Polar.Change V K}
  {B X : Matrix V V K} {R : V → Prop} {D : Decision V K}
  {u : ℤ} {s : Scan.State (Polar.H V) K} {a d N : ℕ} {F : Finset V}
  {v : Axis V} {β : MM.Bank} {ε γ : ℝ}

theorem step (w : Departure x t s P Y L D d c θ) (p : Place x g)
    (q : ProperMotion P x t D) :
    Effect P x (move P.mate x D d) L (Tier.moved P.mate x L D d) g t d
      (Tier.combined P.mate x D d) := by
  have z := w.motion
  have m := motion_field z
  have r (i : V) (h : P.mate i = i ∨ Idle g t i) : ¬ FieldOf P D i :=
    fun f => h.elim f.2 (fun i => f.1 (sleeping w p i))
  refine ⟨?_,z.unit,forward z,backward z,station w p,(station w p).inv,?_,?_,?_,?_,?_,?_,?_,
    fun i => stationary w p⟩
  · rw [Patch.same_B z];exact z.total
  · intro i h
    exact Arbor.moving_price (P:=P.toInput) w.valid i h
  · exact fun i h g => fixedPrice z (q i h g)
  · intro i u j
    by_contra e
    exact r i u (m i j e).1
  · exact fun i h => m.column (r i h)
  · exact fun i u => fixedPrice z (sleeping w p u)
  · exact fun i u => (Patch.unchanged z (sleeping w p u)).1
  intro i u e
  obtain ⟨a,_,h⟩ := Patch.unchanged z (sleeping w p u)
  rw [a,e] at h
  exact h

theorem history (p : Place x g) (k : ∀ i, i ∈ F ↔ ¬Idle g t i)
    (act : ∀ i ∈ t, P.mate i = i)
    (r : Flight.Path P Y (· ∈ F) t c θ x L b y M A) :
    Place y g ∧ Effect P x y L M g t b A := by
  induction r with
  | zero => exact ⟨p,.start ..⟩
  | align v q ih =>
    obtain ⟨a,w⟩ := turn q ih.1 k _ act
    exact ⟨a,ih.2.join w⟩
  | shift v w r h ih => exact ⟨destination w ih.1,ih.2.join (step w ih.1 r)⟩

end Weak

end
end FastLDMI.Gliding
