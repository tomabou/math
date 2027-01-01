import FastLDMI.Tier.Balance.Mass

/-! # An earliest large fiber is a balanced split candidate -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Balance
open Polar Bundle Arbor Motion Port Sectional Gliding.Weak Weak WeakPrice RestorePrice
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
    [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
    {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
    {X A B : Matrix V V K} {x y : Store V K} {c d : V → Prop} {h i j : V}
    {q p : V → ℤ} {e : U → V} {C D J : Finset V}
    {m n a b : ℕ}


variable {δ : ℤ} {t r : Finset V} {g : V → V} {alg : Algorithm V K} {κ : ℕ}

variable {R : Matrix V V K}

variable {σ τ : V → V}

variable {F G E : Matrix V V K}

variable {w l : ℤ} {k : V → V}

variable {g₁ g₂ : V → V} {q₁ q₂ : V → ℤ}

variable {X₀ X₁ : Matrix V V K}

variable {u₀ u₁ u₂ : Point V K}

variable {ξ : Base V K} {w₀ w₁ w₂ : Tiny.Work V K}

variable {v : Axis V}

variable {s : ℕ} {α β : RestorePrice.Jobs V K} {ρ : RestorePrice.Move V}


variable {r₀ r₁ : Moment V} {c₀ c₁ : Cut V} {T : Agenda V} {H : Sequence ξ s T} 
variable {d₀ d₁ : Groups V}


def large (H : Sequence ξ s T) (k : V → V) (h : V) (a : ℕ) :=
  ∃ i, mass ξ.low.m k h ≤ 3 * weight ξ.low.m k h (H.state a).m i

theorem union_count (g k : V → V) (h : V)
    {o : V} (a : ∀ j, g₂ j = g₂ i → g₁ j = g₁ i ∨ g₁ j = g₁ o) :
    weight g k h g₂ i ≤ weight g k h g₁ i + weight g k h g₁ o := by
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro j v
  obtain ⟨x,y,z⟩ := in_part.mp v
  exact mem_union.mpr ((a _ z).imp (fun r => in_part.mpr ⟨x,y,r⟩)
    (fun r => in_part.mpr ⟨x,y,r⟩))

theorem Sequence.bottom (H : Sequence ξ s T) (k : V → V) (h : V)
    (z : 1 < mass ξ.low.m k h) (u : large H k h 0) :
    ∃ e ∈ T.choices, good ξ.low.m k h e := by
  obtain ⟨i,t⟩ := u
  obtain ⟨e,r,b,d⟩ := H.leaves i
  refine ⟨e,r,?_⟩
  rw [good,(H.choices e r).labels,b,d,H.start]
  rw [H.start] at t
  change _ ≤ 3*weight ξ.low.m k h ξ.low.m i at t
  have a := head_weight ξ.low.m k h i
  exact ⟨z,t,show 3*weight ξ.low.m k h ξ.low.m i ≤ _ by omega⟩

theorem Sequence.next (H : Sequence ξ s T) (k : V → V) (h : V)
    (z : 1 < mass ξ.low.m k h) (u : large H k h (a+1)) (v : ¬large H k h a)
    (r : a+1 ≤ T.last.index) : ∃ e ∈ T.choices, good ξ.low.m k h e := by
  obtain ⟨i,t⟩ := u
  rcases H.binary a r i with fixed | ⟨e,d,y,b,j,w⟩
  · refine (v ⟨i,t.trans (Nat.mul_le_mul_left 3 (card_le_card ?_))⟩).elim
    intro l h
    obtain ⟨p,q,o⟩ := in_part.mp h
    exact in_part.mpr ⟨p,q,fixed l o⟩
  refine ⟨e,d,?_⟩
  have f (j : V) : 3*weight ξ.low.m k h (H.state a).m j < mass ξ.low.m k h :=
    lt_of_not_ge fun u => v ⟨j,u⟩
  have c := union_count ξ.low.m k h w
  rw [good,(H.choices e d).labels,y,weight,←part_key (g:=ξ.low.m) (k:=k) (h:=h) b,←weight]
  exact ⟨z,t,by have := f i;have := f j;omega⟩

theorem exists_good (u : Correct H d₀) (i : V)
    (z : 1 < mass ξ.low.m d₀.key (d₀.key i)) :
    ∃ e ∈ T.choices, good ξ.low.m d₀.key (d₀.key i) e := by
  classical
  let X := large H d₀.key (d₀.key i)
  have x : X (d₀.tick i).index := ⟨i,by rw [complete u];omega⟩
  have y : ∃ a, X a := ⟨_,x⟩
  have h : Nat.find y ≤ T.last.index := (Nat.find_min' y x).trans (u.valid i).early
  have d := Nat.find_spec y
  cases t : Nat.find y with
  | zero => exact H.bottom _ _ z (t ▸ d)
  | succ a =>
    exact H.next _ _ z (t ▸ d) (Nat.find_min y (by omega : a < Nat.find y)) (by omega)
end
end FastLDMI.Tier.Balance
