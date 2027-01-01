import FastLDMI.Tier.Balance.Frame

/-! # Weights count distinct unresolved bottom components -/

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


def heads (g : V → V) := univ.filter fun i => g i = i

def pile (g k : V → V) (h : V) := (heads g).filter fun i => k i = h

def mass (g k : V → V) (h : V) := (pile g k h).card

def part (g k : V → V) (h : V) (z : V → V) (i : V) :=
  (pile g k h).filter fun j => z j = z i

def weight (g k : V → V) (h : V) (z : V → V) (i : V) :=
  (part g k h z i).card

def fair (m a : ℕ) := 1 < m ∧ m ≤ 3*a ∧ 3*a ≤ 2*m

def good (g k : V → V) (h : V) (e : Cut V) :=
  fair (mass g k h) (weight g k h e.tick.key e.head)

@[simp] theorem in_heads : i ∈ heads g ↔ g i = i := by simp [heads]

@[simp] theorem in_pile : i ∈ pile g k h ↔ g i = i ∧ k i = h := by simp [pile]

@[simp] theorem in_part : i ∈ part g k h g₁ j ↔ g i = i ∧ k i = h ∧ g₁ i = g₁ j :=
  by simp [part,and_assoc]

theorem head_weight (g k : V → V) (h i : V) : weight g k h g i ≤ 1 := by
  unfold weight
  refine card_le_one.mpr ?_
  intro a r b t
  obtain ⟨e,_,f⟩ := in_part.mp r
  obtain ⟨u,_,v⟩ := in_part.mp t
  exact e.symm.trans ((f.trans v.symm).trans u)

theorem pile_zero (u : Merges g k) (a : g (g i) = g i) :
    g i ∈ pile g k (k i) := in_pile.mpr ⟨a,u a⟩

theorem mass_pos (u : Correct H d₀) (i : V) :
    0 < mass ξ.low.m d₀.key (d₀.key i) :=
  card_pos.mpr ⟨_,pile_zero u.first (ξ.cache.fixed i trivial)⟩

theorem mass_low (u : Correct H d₀) (a : mass ξ.low.m d₀.key (d₀.key i) ≤ 1)
    (e : d₀.key i = d₀.key j) : ξ.low.m i = ξ.low.m j := by
  have x := pile_zero u.first (ξ.cache.fixed i trivial)
  have y := pile_zero u.first (ξ.cache.fixed j trivial)
  rw [←e] at y
  exact card_le_one.mp a _ x _ y

theorem mass_single (u : Correct H d₀) (i : V) (a : ξ.mate i = i) :
    mass ξ.low.m d₀.key (d₀.key i) ≤ 1 := by
  refine card_le_one.mpr ?_
  intro j r h t
  exact (u.clean.2 i a j (in_pile.mp r).2).trans (u.clean.2 i a h (in_pile.mp t).2).symm

theorem part_key (e : g₁ i = g₁ j) : part g k h g₁ i = part g k h g₁ j := by
  ext t; simp only [in_part,e]

theorem complete (u : Correct H d₀) (i : V) :
    weight ξ.low.m d₀.key (d₀.key i) (H.state (d₀.tick i).index).m i =
      mass ξ.low.m d₀.key (d₀.key i) := by
  rw [weight,←(u.valid i).labels,part,mass]
  congr 1
  exact filter_true_of_mem fun j r => (u.localize (in_pile.mp r).2.symm).symm
end
end FastLDMI.Tier.Balance
