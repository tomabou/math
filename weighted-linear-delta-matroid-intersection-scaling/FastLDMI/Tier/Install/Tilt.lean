import FastLDMI.Tier.Install.Clear
import FastLDMI.World.Toll

/-! # Contact inequalities transported simultaneously for all site distances -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Install
open Polar Arbor Pulse Rewrite Traverse Sectional MM MM.Schur
noncomputable section
variable {V I K : Type} [DecidableEq V] [Fintype V] [Field K]
  {m n k : ℕ} {r : Axis V} {e : V ≃ Fin m} {i j h : V}
  {M B J L : Matrix V V K} {P : Book V K} {U : Store V K}
  {x : Traverse.State V K} {D : Finset V} {T : Finset (Fin m)} {θ : V → V}
  {F : Stream.Jobs V K k} {v : Reform.Archive K k m} {α : Fin k}
  {Y : Bin V K} {b : Bed V K} {c : V → Twig V K}

variable {P₀ : Book V K} {O : Polar.Change V K} {l t : ℤ}
  {policy : Policy} {z : Route.Locus policy F} {X : Stream.Square K m k}
  {a b₀ : ℕ} {R : Rect K k m} {u u₀ : Store V K}
  {j₀ : ℕ} {d : j₀ ≤ k} {y : Traverse.State V K} {w : Traverse.Entry V K}
  {s : V → K}


open Polar.Bundle
variable {G : Type} {g : V → G} {dist : G → G → ℤ}
  {A : Polar.Change V K} {p q d₀ : V → ℤ}


theorem tilted (a : Grouped g A) (f : Preserves q p A)
    (u : ∀ i j, g i = g j → d₀ i = d₀ j) :
    Respects (tilt q d₀) (tilt p d₀) A := by
  intro i j n
  have y := f.filtered n
  have t : d₀ (slot i) = d₀ (slot j) := u _ _ (a n)
  have m (q : V → ℤ) (i : H V) : tilt q d₀ i = price q i + d₀ (slot i) := by
    cases i <;> rfl
  rw [m,m,t]
  exact add_le_add_left y _

theorem lower (a : Grouped g A) (f : Preserves q p A)
    (h : Horizontal O) (s : Iso O)
    (w : O * slide B = slide M * A) (y : ∑ i, q i = ∑ i, p i)
    (u : ∀ i j, g i = g j → d₀ i = d₀ j)
    (b : Respects (-p + d₀) (p + d₀) B) :
    Respects (-q + d₀) (q + d₀) M := by
  have m : slide (-M) * O = A * slide (-B) := by
    calc
      _ = slide (-M) * (O * slide B) * slide (-B) := by
        rw [Matrix.mul_assoc _ (_ * _),Matrix.mul_assoc,slide_mul,add_neg_cancel,
          slide_zero,Matrix.mul_one]
      _ = _ := by
        rw [w,←Matrix.mul_assoc,slide_mul,neg_add_cancel,slide_zero,Matrix.one_mul]
  have t := h.contact (B:=-M) (d:=d₀) (q:=q) (r:=p) s (by
    rw [m]
    exact (tilted a f u).mul (tilt_slide b.neg)) y
  simpa using t.neg

theorem price_transfer (a : Grouped g A) (f : Preserves q p A)
    (h : Horizontal O) (s : Iso O)
    (w : O * slide B = slide M * A) (y : ∑ i, q i = ∑ i, p i)
    (v : Fares g dist p B)
    (d : ∀ i, dist (g i) (g i) = 0)
    (t : ∀ i j k, dist (g i) (g k) ≤ dist (g i) (g j) + dist (g j) (g k)) :
    Fares g dist q M := by
  intro i j n
  have k := lower a f h s w y (d₀:=fun u => dist (g u) (g j))
    (fun _ _ e => congrArg (fun w => dist w (g j)) e) (by
      intro x y m
      have := v m
      have := t x y j
      simp only [Pi.add_apply,Pi.neg_apply]
      omega) n
  simp only [Pi.add_apply,Pi.neg_apply,d] at k
  omega


end
end FastLDMI.Tier.Install
