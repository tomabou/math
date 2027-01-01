import FastLDMI.Window.Watch.Solid

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Motion Star Scan
noncomputable section
namespace Watch
open Patch Foil DTree Total
open MM (Result)
open Polar.Bundle Polar.Port
open Arms.Dag (steps)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
  {i j h k : V} {F J t : Finset V} {m : V → V} {q : V → ℤ}
  {u θ c : ℤ} {P : Tier.Book V K} {Y : Tier.Bin V K}
  {A B X : Matrix V V K} {M L : Polar.Change V K}
  {x y z : Store V K} {v : Axis V} {u₀ : Axis (H V)} {n b d : ℕ}
  {R T : V → Prop} {D : Decision V K} {order : List V} {κ : ℕ}
  {z₁ : Trace (H V)} {r : H V → ℕ} {α : H V}
  {E E' : Data (H V) K} {a a' : Papers (H V) K} {s s₀ : State (H V) K}
  {p : Keys (H V)} {g : Notebook (H V) K} {U : Sheet (H V) K}
variable {o : Setup P Y x L t c θ} {w : ℕ} {h₀ : Index (H V)}
  {j₀ : Result (ResultOf V K)}

def branch (n κ w : ℕ) := base n κ + Cost.price κ*(12*(n+1)*w)

theorem next_cost {k₀ k₁ t₀ t₁ c₀ c₁ w : ℕ}
    (p : k₀ ≤ k₁ + 60*(n+1))
    (h : k₁+t₀+c₀ ≤ c₁ + Total.toll n κ t₁) {t₂ : ℕ} (l : t₂ ≤ w) :
    k₀+t₀+(c₀+Cost.price κ*(12*(n+1)*t₂)) ≤
      c₁+Cost.price κ*(12*(n+1)*t₁) + branch n κ w := by
  have y := Nat.mul_le_mul_left (Cost.price κ) (Nat.mul_le_mul_left (12*(n+1)) l)
  unfold branch base
  unfold Total.toll at h
  omega

def openings (x : Store V K) (D : Decision V K) (y : Store V K) :=
  1 + 2 * Gain.dim x D y + 3 * Gain.fall x D y

structure Promised (E : Data (H V) K) (a : Papers (H V) K)
    (x : Store V K) (t F : Finset V) (r : H V → ℕ) (κ : ℕ) : Prop where
  ready : Prepared E (display x t) r κ a
  marked : Marked E t a.trace F

structure Predicted (o : Setup P Y x L t c θ) (E : Data (H V) K) (a : Papers (H V) K)
    (r : H V → ℕ) (κ : ℕ) (s : State (H V) K) (j₀ : Result (ResultOf V K)) : Prop where
  chosen : o.Selected j₀.value.answer s
  detail : ∃ s₀ g p w,
    Forecast o E a r κ s₀ s g p j₀.value.answer j₀.value.sheet w ∧
      j₀.cost ≤ w + 60*(Fintype.card (H V)+1)

theorem Validated.predict (j : Validated E a x t c r κ j₀) (o : Setup P Y x L t c θ) :
    ∃ s, Predicted o E a r κ s j₀ := by
  obtain ⟨s₀,s,g,p,w,f,y⟩ := j.scan o
  exact ⟨s,f.valid,s₀,g,p,w,f,y⟩

theorem Predicted.marks (e : Predicted o E a r κ s j₀) (i : Marked E t a.trace F)
    (w₀ : Departure x t s P Y L j₀.value.answer u c θ) : F ⊆ Gain.full j₀.value.answer := by
  obtain ⟨_,_,_,_,q,_⟩ := e.detail
  exact keep_marks o q i w₀

end Watch

end
end FastLDMI.Gliding
