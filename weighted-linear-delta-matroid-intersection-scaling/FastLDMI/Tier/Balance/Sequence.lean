import FastLDMI.Tier.Target.Finish

/-! # The old restoration history as a chain of binary joins -/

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



structure Moment (V : Type) where
  index : ℕ
  key : V → V
  price : V → ℤ
  rows : V → V

structure Cut (V : Type) where
  head : V
  tick : Moment V

structure Agenda (V : Type) where
  last : Moment V
  choices : List (Cut V)

structure Groups (V : Type) where
  key : V → V
  tick : V → Moment V

structure Recorded (ξ : Base V K) (f : ℕ → Point V K) (owner : V → V)
    (n : ℕ) (r : Moment V) : Prop where
  early : r.index ≤ n
  labels : r.key = (f r.index).m
  prices : r.price = (f r.index).q
  rows : ∀ i, ξ.mate i ≠ i → ∀ j, ξ.mate j ≠ j →
    ξ.reads (r.rows i) j = (f r.index).A i j
  owned : ∀ i, ξ.mate i ≠ i → owner (r.rows i) = i

def Binary (L : List (Cut V)) (n : ℕ) (g k : V → V) :=
  ∀ i, (∀ j, k j = k i → g j = g i) ∨
    (∃ e ∈ L, e.tick.index = n ∧ k i = k e.head ∧
      ∃ h, ∀ j, k j = k i → g j = g i ∨ g j = g h)

structure Sequence (ξ : Base V K) (s : ℕ) (T : Agenda V) where
  state : ℕ → Point V K
  axis : V → V
  start : state 0 = origin ξ.low
  stop : state T.last.index = ξ.top
  paths : ∀ t, t ≤ T.last.index → Prefix ξ.low ξ.mate ξ.cross (state t)
  drift : ∀ t, t ≤ T.last.index → Drift ξ.low.q (state t) s
  after : ∀ a b, a ≤ b → b ≤ T.last.index → After ξ.mate ξ.cross (state a) (state b)
  last : Recorded ξ state axis T.last.index T.last
  choices : ∀ e ∈ T.choices, Recorded ξ state axis T.last.index e.tick
  leaves : ∀ i, ∃ e ∈ T.choices, e.tick.index = 0 ∧ e.head = i
  binary : ∀ t, t+1 ≤ T.last.index →
    Binary T.choices (t+1) (state t).m (state (t+1)).m


variable {r₀ r₁ : Moment V} {c₀ c₁ : Cut V} {T : Agenda V} {H : Sequence ξ s T} 
variable {d₀ d₁ : Groups V}


def Sequence.jobs (H : Sequence ξ s T) (d : Groups V) : RestorePrice.Jobs V K :=
  ⟨d.key,fun i => H.state (d.tick i).index⟩

def Sequence.valid (H : Sequence ξ s T) := Recorded ξ H.state H.axis T.last.index

theorem Sequence.later (H : Sequence ξ s T) (x : a ≤ b) (y : b ≤ T.last.index) :
    Merges (H.state a).m (H.state b).m := WeakPrice.Track.merge (H.after a b x y)

theorem Sequence.top (H : Sequence ξ s T) : T.last.key = ξ.top.m := by
  rw [H.last.labels,H.stop]

structure Correct (H : Sequence ξ s T) (d : Groups V) : Prop where
  clean : Clean ξ.mate d.key
  first : Merges ξ.low.m d.key
  last : Merges d.key ξ.top.m
  idempotent : ∀ i, d.key (d.key i) = d.key i
  uniform : ∀ ⦃i j⦄, d.key i = d.key j → d.tick i = d.tick j
  valid : ∀ i, H.valid (d.tick i)
  localize : ∀ ⦃i j⦄, d.key i = d.key j → (d.tick i).key i = (d.tick i).key j
  together : ∀ ⦃i j t⦄, t ≤ (d.tick i).index → t ≤ (d.tick j).index →
    (H.state t).m i = (H.state t).m j → d.key i = d.key j

def finish (T : Agenda V) : Groups V := ⟨T.last.key,fun _ => T.last⟩

theorem Sequence.correct (H : Sequence ξ s T) (f : ∀ i, ξ.top.m (ξ.top.m i) = ξ.top.m i) :
    Correct H (finish T) := by
  simp only [finish,H.top]
  refine ⟨ξ.clean,ξ.ordered,fun _ _ r => r,f,fun _ _ _ => rfl,fun _ => H.last,?_,?_⟩
  · intro i j e
    change T.last.key i = T.last.key j
    rw [H.top];exact e
  intro i j t a _ e
  change ξ.top.m i = ξ.top.m j
  rw [←H.stop]
  exact H.later a le_rfl e
end
end FastLDMI.Tier.Balance
