import FastLDMI.Tier.Target.Quota

/-! # Splitting an ordered list of indivisible owners into three batches -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Target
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



variable {η : Words V} {D₀ D₁ D₂ : List (V × V)} {σ₀ : Slots V}

variable {Φ : V → Finset V}


structure Layout (V : Type) where
  a : List (V × V)
  b : List (V × V)
  c : List (V × V)
  len : ℕ

namespace Layout

variable {r₀ : Layout V} {d₀ : ℕ}


def empty (V : Type) : Layout V := ⟨[],[],[],0⟩

def push (d₀ : ℕ) (D : List (V × V)) (r : Layout V) : Layout V :=
  if D.length + r.len ≤ d₀ then ⟨D++r.a,r.b,r.c,D.length+r.len⟩
  else if r.len ≤ d₀ then ⟨r.a,D++r.b,r.c,D.length+r.len⟩
  else ⟨r.a,r.b,D++r.c,D.length+r.len⟩

theorem len_push (d₀ : ℕ) (D : List (V × V)) (r : Layout V) :
    (push d₀ D r).len = D.length + r.len := by
  unfold push; split_ifs <;> rfl

structure Bound (d₀ : ℕ) (r : Layout V) : Prop where
  sum : r.len = r.a.length + r.b.length + r.c.length
  one : r.a.length ≤ d₀
  two : r.b.length ≤ d₀
  before : r.len ≤ d₀ → r.b.length = 0 ∧ r.c.length = 0
  after : d₀ < r.len → d₀ < r.a.length + r.b.length

theorem bound_empty (d₀ : ℕ) : Bound d₀ (empty V) := by
  constructor <;> simp [empty]

theorem Bound.next (u : Bound d₀ r₀) (h : D₀.length ≤ d₀) :
    Bound d₀ (push d₀ D₀ r₀) := by
  obtain ⟨a,b,c,d,e⟩ := u
  by_cases t : D₀.length+r₀.len ≤ d₀
  · obtain ⟨v,w⟩ := d (by omega)
    rw [push,if_pos t]
    constructor <;> simp only [List.length_append] <;> omega
  rw [push,if_neg t]
  split
  · obtain ⟨v,w⟩ := d (by assumption)
    constructor <;> simp only [List.length_append] <;> omega
  have := e (by omega)
  constructor <;> simp only [List.length_append] <;> omega

theorem Bound.three (u : Bound d₀ r₀) (h : r₀.len ≤ 2*d₀) :
    r₀.c.length ≤ d₀ := by
  obtain ⟨a,b,c,d,e⟩ := u
  by_cases t : r₀.len ≤ d₀
  · have := d t; omega
  have := e (by omega);omega

def has (r : Layout V) (h j : V) :=
  (h,j) ∈ r.a ∨ (h,j) ∈ r.b ∨ (h,j) ∈ r.c

theorem push_has (d₀ : ℕ) (D : List (V × V)) (r : Layout V) (h j : V) :
    (push d₀ D r).has h j ↔ (h,j) ∈ D ∨ r.has h j := by
  unfold has push
  split_ifs <;> simp only [List.mem_append] <;> tauto

end Layout
end
end FastLDMI.Tier.Target
