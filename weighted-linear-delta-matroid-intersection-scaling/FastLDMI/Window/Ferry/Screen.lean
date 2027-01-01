import FastLDMI.Window.Ferry.Cold
import FastLDMI.Window.Weak.Quiet
import FastLDMI.Window.Weak.Prices

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Gliding
open Polar Arbor Motion
noncomputable section
namespace Ferry
open Tier (Book Bin Cache)
open Tier.Sectional (Closed)
open Conform Canopy Patch Transit
open MM (Result)
open Arms.Dag (steps)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j k : V} {F t : Finset V} {m : V → V}
  {u θ c l : ℤ} {P : Tier.Book V K} {Y : Tier.Bin V K}
  {A B X : Matrix V V K} {M L : Polar.Change V K}
  {x y z : Store V K} {v : Axis V} {n b d : ℕ} {R : V → Prop}
  {D : Decision V K} {s : Scan.State (H V) K}

variable {E G : Type} {g : V → E} {a : E → E → ℤ} {r : V → ℤ} {h : V → G} {w : G → G → ℤ}

variable {cold : V → Bool}

theorem fence_retreat (q : ∀ i ∈ t, cold i = false) (u : ℤ) :
    Retreat cold (fence u) cold (fence (u-1)) (fun i => if cold i then 0 else 1) 1 t := by
  refine ⟨fun i => ?_,fun i j a z => ?_,fun i j z => ?_,fun _ _ h => h,fun i => ?_⟩
  · split <;> omega
  · rw [←z,q j a];simp
  · unfold fence
    rw [if_neg z,if_neg z]
    cases e₁ : cold i <;> cases e₂ : cold j <;> simp [e₁,e₂] at z ⊢ <;> omega
  simp [fence]

theorem fence_pos (h : l < u) (i j : V) (q : cold i ≠ cold j) :
    0 < fence (u-l) (cold i) (cold j) := by rw [fence,if_neg q];omega

theorem protectedAt (p : Trip P Y R t c θ x L l y M A)
    (q : ∀ i ∈ t, cold i = false) (b₀ : Placed cold (fence u) x.toBed)
    (v₀ : l ≤ u) : Placed cold (fence (u-l)) y.toBed := by
  induction p with
  | zero => rw [sub_zero];exact b₀
  | align p q ih => exact mirror q.mirror (ih v₀)
  | shift p w ih =>
    rw [←sub_sub]
    exact transfer w (ih (by omega)) (fence_pos (by omega)) (fence_retreat q _)

theorem freely {r : V → ℤ} {p : Twig V K} (w : Tier.Stored P Y R i r L p)
    (q : Tier.EmptyOn Y R) (u : ℤ) : Tier.Guard Y R i p u := by
  induction w generalizing u with
  | point | pair => simp [Tier.Guard]
  | @fork P Y R i r L l f x A g w h ih =>
    have e : ¬ Tier.Pinned Y R i := by
      intro k
      have z := k _ w.center
      rw [q _ w.center] at z
      contradiction
    rw [Tier.Guard,if_neg e]
    exact fun j z => ih j z (fun i d => q _ d.1) _
  | held w =>
    have z := w.owner _ w.center
    rw [q _ w.center] at z
    contradiction

theorem freed (s : Cache P Y All x L) (q : Tier.EmptyOn Y All) (u : ℤ) :
    Tier.Clear Y All x u :=
  fun i v => freely (s.stored i v) (fun _ j => q _ j.1) _

theorem singles (p : Trip P Y R t c θ x L l y M A) (q : Singles P.toInput t)
    (a₀ : P.mate i = i) : y.q i = if i ∈ t then x.q i - l else x.q i := by
  induction p with
  | zero => simp
  | align p w ih =>
    rw [((Weak.target w).idle (fun z => z.2 a₀)).2.1,ih]
  | @shift j y M A D p w ih =>
    by_cases m₀ : i ∈ t
    · rw [if_pos m₀] at ih ⊢
      change (advance P.mate y D 1).q i = _
      rw [Arbor.moving_price (P:=P.toInput) w.valid i m₀,ih]
      ring
    rw [Weak.fixedPrice w.motion (w.proper _ a₀ m₀),ih,if_neg m₀,if_neg m₀]

end Ferry

end
end FastLDMI.Gliding
