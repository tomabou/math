import FastLDMI.Conjugate.Run
import FastLDMI.Prefer.Main

open Matrix Finset
open LDMI hiding depth
open scoped Matrix symmDiff
namespace FastLDMI.Reframe
open Polar Arbor Unroll Replay
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Input V K} {D : Finset V} {A B L N G F O : Matrix V V K} {i j : V}
  {n k t : ℕ} {s E : Fin k → Event V K} {o : Event V K} {w : Path P D s}
open Peel Crossing
variable {J : Finset (Fin k)} {a b : Fin k} {U : Finset V} {v : Axis V}
variable {N₀ : ℕ → Matrix V V K} {π : ℕ → V → ℤ} {g : Fin k → Action V K}
  {X : Store V K}
open Fold
local notation "ticket" => (Fold.labels s g π)
local notation "entries" => (Fold.expose v (Response.began w Q) s g (sheet s g π N₀ Q))
open Pulse
variable [DecidableEq K] {ε S Y b₁ c₁ : ℝ} {β R M H u p d : ℕ} {T : MM.Kernels}
open Conjugate
variable {x : Store V K}

/-- Both endpoint bounds are proved using the same physical pivot. -/
structure Exchange (P Q : Input V K) (D : Finset V) (X : Store V K)
    (L : Matrix V V K) : Prop where
  forest : Forest P All X L
  normal : Tier.Normal (Fintype.card V+1) .empty All X
  pivot : PivotAt P Q X.q D
  before : ∀ {k : ℕ} {s : Fin k → Event V K} (w : Path P D s),
    w.x k = stripe X → w.L k = L → Spread s D D.card
  after : ∀ {x : Store V K} {N : Matrix V V K},
    Assembled P Q D X.toBed x L N →
    ∀ {k : ℕ} {s : Fin k → Event V K} (w : Path Q ∅ s),
      w.x k = stripe x → w.L k = N → Spread s D D.card

variable {T₀ I : Type} [Fintype T₀] [DecidableEq T₀] [Fintype I] [DecidableEq I]
  {S₀ : Chart T₀ I K} {t₀ : Finset T₀} {d₀ : Finset I} {A₀ : Mat (Axes T₀ I) K}
  {L₀ : Matrix (Axes T₀ I) (Axes T₀ I) K} {X₀ : Store (Axes T₀ I) K}

theorem exchange (z : S₀.Step t₀ d₀ A₀) (nn : S₀.nonneg)
    (r : ∀ e, S₀.tight ∅ e → e = ∅) (m : Matched S₀ X₀.q)
    (f : Forest (plant S₀) All X₀ L₀)
    (h : Tier.Normal (Fintype.card (Axes T₀ I)+1) .empty All X₀) :
    Exchange (plant S₀) (plant (S₀.forward A₀ t₀ d₀ 0)) (axes t₀ d₀) X₀ L₀ := by
  have p := Distance.pivotAt z m
  have b : (axes t₀ d₀).card = t₀.card+2*d₀.card := by simp [axes,two_mul]
  refine ⟨f,h,p,?_,?_⟩
  · intro k s w a e
    have c := Harvest.closed (w:=w) p.old (e.symm ▸ f) a
    rw [b]
    exact Crossing.before c (by rw [a]; exact m) nn r z.chosen
  intro x N g k s w a e
  have u := p.forest f.toSurface g
  have c := Harvest.closed (w:=w) p.new (e.symm ▸ u) a
  have y := Crossing.after c (by rw [a]; exact Crossing.paid z m f g) nn r z
  rw [b]
  simpa only [mul_zero,Nat.mul_zero,Nat.zero_mul,Nat.add_zero] using y

end
end FastLDMI.Reframe
