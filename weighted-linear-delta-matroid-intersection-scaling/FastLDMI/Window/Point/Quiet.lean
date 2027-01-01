import FastLDMI.Window.Point.Repair

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Motion Star Scan
noncomputable section
namespace Point
open Cruise SpanRun Transit
open Tier.Sectional (remainder remainder_between)
open Canopy (cut Deep mem_cut)
open DTree (Index)
open Patch Foil Total Watch
open MM (Result)
open Polar.Port
open Arms.Dag (steps)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j h k : V} {F J t : Finset V} {m : V → V} {q : V → ℤ}
  {u θ c : ℤ} {P : Tier.Book V K} {Y : Tier.Bin V K}
  {A B X : Matrix V V K} {M L : Polar.Change V K}
  {x y z : Store V K} {v : Axis V} {u₀ : Axis (H V)} {n b d : ℕ}
  {R T : V → Prop} {D δ : Decision V K} {order : List V} {κ : ℕ}
  {f g : V → K} {z₁ : Trace (H V)} {r : H V → ℕ} {s : State (H V) K}

variable {a : V → Star.Kind} {l : ℤ} {f₀ g₀ k₀ : V → K}
  {ρ : V → V → Result K} {π : Plate V K}

variable (w : InForce x a t c z₁) (r₁ : Respects (-x.q) x.q x.B)
    (e : Calm x a) (σ : Designed x z₁ a f)
    (p : Parent x z₁ a i k) (d₀ : due x.m x.q a i)

include w p d₀

theorem apart (b₀ : ∀ i j, x.B i j ≠ 0 → x.m i ≠ x.m j) : x.m k ≠ x.m i := by
  have q₁ := b₀ _ _ p.nonzero
  rw [w.flow.fixed] at q₁;exact q₁

include r₁ e σ

theorem hold : charged x.m x.q f i k * x.B (x.m k) (x.m i) = 0 := by
  by_cases n : f k = 0
  · simp [charged,n]
  have k₀ := σ.scheduled.later n
  have i₀ := p.tight
  have k₁ := w.flow.ascends (σ.scheduled.shear n).1
  have i₁ := w.flow.ascends d₀.1
  suffices x.B (x.m k) (x.m i) = 0 by rw [this,mul_zero]
  by_cases y₀ : x.q (x.m k) + x.q (x.m i) = 0
  · exact SpanRun.quiet e r₁ y₀ (by omega) i₁
  by_contra z
  have h := r₁ z
  rw [Pi.neg_apply] at h
  omega

end Point

end
end FastLDMI.Gliding
