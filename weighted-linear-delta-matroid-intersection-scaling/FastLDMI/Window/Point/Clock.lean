import FastLDMI.Window.Point.Quiet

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

/-- An actual instantaneous shear after l virtual units can have support
only at the equality of a full noncenter and its center. -/
structure Slot (x : Store V K) (a : V → Star.Kind) (g : V → K) (l : ℤ) : Prop where
  legal : Shear x.m a g
  current : Matches x.m (prices x.m a x.q l) g

theorem Slot.dueAt (w : Flow x.m a t x.q c) (k : Slot x a g l) (u : 0 ≤ l)
    (n₁ : g i ≠ 0) : due x.m x.q a i ∧ Cruise.delay x.m x.q i = 2*l := by
  obtain ⟨a₀,b₀⟩ := k.legal n₁
  have v := k.current n₁
  simp only [prices,w.ascends a₀,descends a₀ b₀,mul_one,mul_neg_one] at v
  exact ⟨⟨a₀,b₀,by omega⟩,by unfold Cruise.delay;omega⟩

theorem Slot.shear (a₀ : Schedule x.m a x.q f) (k : Slot x a g l) :
    Shear x.m a (g + Cruise.through x.m x.q f l) := by
  intro i h
  by_cases n : g i = 0
  · apply a₀.saved l
    simpa [n] using h
  exact k.legal n

theorem equality (w : Flow x.m a t x.q c) (a₀ : Schedule x.m a x.q f)
    (r₀ : Cruise.delay x.m x.q i = 2*l)
    (h₀ : g k = instant x.m x.q f l k) :
    (g + Cruise.through x.m x.q f l) k = charged x.m x.q f i k := by
  rw [Pi.add_apply,h₀,← Pi.add_apply,← a₀.sum w,charged,r₀]
  by_cases v : f k = 0
  · simp [v,Cruise.through]
  have := a₀.canonical w v
  simp only [Cruise.through,Cruise.delay]
  split_ifs <;> first | rfl | omega

end Point

end
end FastLDMI.Gliding
