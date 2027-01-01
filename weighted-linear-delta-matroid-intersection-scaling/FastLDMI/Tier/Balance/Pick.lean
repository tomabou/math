import FastLDMI.Tier.Balance.Half

/-! # Selected old cuts and the two active sides -/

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


def side (p₀ : V → Option (Cut V)) (g : V → V) (i : V) :=
  match p₀ (g i) with
  | none => false
  | some e => decide (e.tick.key i = e.tick.key e.head)

def child (p₀ : V → Option (Cut V)) (u d₂ : V → V) (d : Groups V) : Groups V :=
  ⟨fun i => if side p₀ d.key i then d₂ (d.key i) else u (d.key i),
   fun i => if side p₀ d.key i then
     match p₀ (d.key i) with
     | none => d.tick i
     | some e => e.tick
    else d.tick i⟩

def move (p₀ : V → Option (Cut V)) (u k : V → V) : RestorePrice.Move V :=
  ⟨side p₀ k,fun i => u (k i)⟩

structure Chosen (T : Agenda V) (g k : V → V) (p₀ : V → Option (Cut V)) : Prop where
  hit : ∀ ⦃h e⦄, p₀ h = some e → e ∈ T.choices ∧ good g k h e
  miss : ∀ ⦃h⦄, p₀ h = none → ¬∃ e ∈ T.choices, good g k h e

def Leads (p₀ : V → Option (Cut V)) (k : V → V) (b : Bool) (u : V → V) :=
  ∀ h, (∃ i, k i = h ∧ side p₀ k i = b) → k (u h) = h ∧ side p₀ k (u h) = b


variable {p₀ : V → Option (Cut V)} {u d₂ : V → V}


theorem at_cut (r : p₀ (k i) = some c₀) : side p₀ k i ↔ c₀.tick.key i = c₀.tick.key c₀.head :=
  by simp [side,r]

theorem side_case (r : side p₀ k i) : ∃ e, p₀ (k i) = some e ∧ e.tick.key i = e.tick.key e.head := by
  cases a : p₀ (k i) with
  | none => simp [side,a] at r
  | some e => exact ⟨e,rfl,(at_cut a).mp r⟩

theorem active (u : Correct H d₀) (z : Chosen T ξ.low.m d₀.key p₀)
    (a : side p₀ d₀.key i) : ξ.mate i ≠ i := by
  intro w
  obtain ⟨e,a,_⟩ := side_case a
  exact Nat.not_lt_of_ge (mass_single u i w) (z.hit a).2.1

theorem side_fiber (a : Merges g k) (b : p₀ (k i) = some c₀)
    (c : Merges g c₀.tick.key) (e : g i = g j) :
    side p₀ k i = side p₀ k j := by
  simp only [side,←a e,b,c e]

theorem same_side (u : Correct H d₀) (z : Chosen T ξ.low.m d₀.key p₀)
    (e : ξ.low.m i = ξ.low.m j) : side p₀ d₀.key i = side p₀ d₀.key j := by
  cases a : p₀ (d₀.key i) with
  | none => simp only [side,←u.first e,a]
  | some c =>
    have w := H.choices c (z.hit a).1
    exact side_fiber u.first a (by rw [w.labels];exact WeakPrice.Track.merge (H.paths _ w.early)) e

theorem early (u : Correct H d₀) (z : Chosen T ξ.low.m d₀.key p₀)
    (a : p₀ (d₀.key i) = some c₀) (r : c₀.tick.key i = c₀.tick.key c₀.head) :
    c₀.tick.index ≤ (d₀.tick i).index := by
  by_contra t
  have w := z.hit a
  have b := H.choices c₀ w.1
  have x : Merges (d₀.tick i).key c₀.tick.key := by
    rw [(u.valid i).labels,b.labels]
    exact H.later (by omega) b.early
  have e : weight ξ.low.m d₀.key (d₀.key i) c₀.tick.key c₀.head =
      mass ξ.low.m d₀.key (d₀.key i) := by
    unfold weight part mass
    congr 1
    exact filter_true_of_mem fun _ p => (x (u.localize (in_pile.mp p).2.symm)).symm.trans r
  obtain ⟨h,_,g⟩ := w.2
  omega
end
end FastLDMI.Tier.Balance
