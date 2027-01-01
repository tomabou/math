import FastLDMI.Window.Weak.Quiet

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

theorem turn (w : Canopy.Reshape P Y (· ∈ F) x y A)
    (e : Place x g) (k : ∀ i, i ∈ F ↔ ¬Idle g t i) (L : Polar.Change V K) (act : ∀ i ∈ t, P.mate i = i) :
    Place y g ∧ Effect P x y L (basis A * L) g t 0 A := by
  have a := w.mirror
  have r := target w
  have z := r.confined
  have f : LocalTo g A := via a.aligned e.root
  have i : LocalTo g A⁻¹ := f.inv
  have n (j : V) (h : Idle g t j) : j ∉ F := fun y => (k _).mp y h
  have h (j : V) (p : P.mate j = j ∨ Idle g t j) : ¬ (j ∈ F ∧ P.mate j ≠ j) :=
    fun v => p.elim (fun t => v.2 t) (fun t => n _ t v.1)
  refine ⟨⟨?_,?_⟩,a.total _,a.compatible.unit,?_,?_,f,i,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [a.contact]; exact (i.tr.mul e.contact).mul i
  · intro j
    have b := (a.labels _ _).mpr (a.fixed j)
    rw [←e.root (y.m j),b,e.root]
  · simpa only [Nat.cast_zero,add_zero] using a.compatible.filt
  · simpa only [Nat.cast_zero,add_zero] using a.compatible.inv.filt
  · intro i p
    simp only [Nat.cast_zero,sub_zero]
    exact (r.idle (h i (.inl (act _ p)))).2.1
  · intro i h' _
    exact (r.idle (h i (.inl h'))).2.1
  · intro i p j
    by_contra q
    exact h i p (z i j q).1
  · exact fun i p => z.column (h i p)
  · exact fun i p => (w.idle (n _ p)).2.1
  · exact fun i p => (w.idle (n _ p)).1
  · exact fun i p _ => (w.idle (n _ p)).2.2
  intro i p j
  rw [a.contact]
  exact same_row e.contact n (confined_inv w.confined a.compatible.unit) p j

end Weak

end
end FastLDMI.Gliding
