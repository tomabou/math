import FastLDMI.Tier.WeakPrice.Export

/-! # One recursion level labels all restricted weak subproblems simultaneously -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.RestorePrice
open Polar Bundle Arbor Motion Port Sectional Gliding.Weak Weak WeakPrice
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
    [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
    {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
    {X A B : Matrix V V K} {x y : Store V K} {c d : V → Prop} {h i j : V}
    {q p : V → ℤ} {e : U → V} {C D J : Finset V}
    {m n a b : ℕ}


variable {δ : ℤ} {t r : Finset V} {g : V → V} {alg : Algorithm V K} {κ : ℕ}

variable {z : Store V K} {R : Matrix V V K} {f u : Action V K}

variable {σ τ : V → V}

variable {F G E : Matrix V V K}

variable {w l : ℤ} {k : V → V}

variable {g₁ g₂ : V → V} {q₁ q₂ : V → ℤ}

variable {X₀ X₁ : Matrix V V K}

variable {u₀ u₁ u₂ : Point V K}

variable {ξ : Base V K} {w₀ w₁ w₂ : Tiny.Work V K}

variable {v : Axis V}


structure Jobs (V K : Type) where
  key : V → V
  tip : V → Point V K

structure Sound (ξ : Base V K) (s : ℕ) (D : Jobs V K) : Prop where
  clean : Clean ξ.mate D.key
  first : Merges ξ.low.m D.key
  last : Merges D.key ξ.top.m
  constant : ∀ ⦃i j⦄, D.key i = D.key j → D.tip i = D.tip j
  contain : ∀ ⦃i j⦄, D.key i = D.key j → (D.tip i).m i = (D.tip i).m j
  path : ∀ i, Prefix ξ.low ξ.mate ξ.cross (D.tip i)
  drift : ∀ i, Drift ξ.low.q (D.tip i) s

structure Move (V : Type) where
  down : V → Bool
  other : V → V

structure Branch (ξ : Base V K) (s : ℕ) (H U : Jobs V K) (z : Move V) : Prop where
  upper : Sound ξ s H
  child : Sound ξ s U
  real : ∀ ⦃i⦄, z.down i → ξ.mate i ≠ i
  partition : ∀ i j, U.key i = U.key j ↔ H.key i = H.key j ∧ z.down i = z.down j
  target : ∀ ⦃i⦄, z.down i → H.key (z.other i) = H.key i ∧ z.down (z.other i) = false
  keep : ∀ ⦃i⦄, z.down i = false → U.tip i = H.tip i
  path : ∀ ⦃i⦄, z.down i → After ξ.mate ξ.cross (U.tip i) (H.tip i)
  apart : ∀ ⦃i j⦄, z.down i → z.down j = false → H.key i = H.key j →
    (U.tip i).m j ≠ (U.tip i).m i

variable {s : ℕ} {α β : Jobs V K} {ρ : Move V}

def Paid (ξ : Base V K) (α : Jobs V K) (w : Tiny.Work V K)
    (A : Matrix V V K) (l : ℤ) :=
  ∀ i, ξ.mate i ≠ i → Dominates (α.tip i) w.output.q A i l

def Ready (ξ : Base V K) (m : ℕ) (δ : ℤ) (α : Jobs V K)
    (w : Tiny.Work V K) (l : ℤ) :=
  ∃ M A, Zone ξ m δ α.key w M A ∧ Paid ξ α w A l

theorem CleanTag (z : Clean σ g) (a : σ i ≠ i) : σ (g i) ≠ g i := by
  intro v
  have h := z.2 _ v i (z.1 _ v).symm
  exact a ((congrArg σ h).trans (v.trans h.symm))

theorem real_group (z : Clean σ g) (a : σ i ≠ i) (h : g i = g j) :
    σ j ≠ j := fun v => a (by rw [z.2 _ v i h,v])

theorem CleanAway (z : Clean σ g) (a : σ i = i) (b : σ j ≠ j) :
    i ≠ g j := fun t => CleanTag z b (t ▸ a)

theorem Branch.merges (q : Branch ξ s α β ρ) : Merges β.key α.key :=
  fun _ _ h => ((q.partition _ _).mp h).1

theorem Branch.sides (q : Branch ξ s α β ρ) (h : β.key i = β.key j) :
    ρ.down i = ρ.down j := ((q.partition _ _).mp h).2

theorem Branch.other (q : Branch ξ s α β ρ) (h : ρ.down i) :
    ξ.mate (ρ.other i) ≠ ρ.other i :=
  real_group q.upper.clean (q.real h) (q.target h).1.symm

theorem Branch.sibling (q : Branch ξ s α β ρ) (h : ρ.down i)
    (u : ρ.down j = false) (b : α.key i = α.key j) :
    β.key (ρ.other i) = β.key j :=
  (q.partition _ _).mpr ⟨(q.target h).1.trans b,(q.target h).2.trans u.symm⟩

end
end FastLDMI.Tier.RestorePrice
