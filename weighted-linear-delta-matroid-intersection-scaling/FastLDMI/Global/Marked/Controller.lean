import FastLDMI.Global.Marked.Side

/-! # Physical hardware for a marked interval -/

open Matrix Finset LDMI LDMI.Check Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Marked
open Numeric Numeric.Dynamic Polar Arbor Scaling
noncomputable section

variable {T I K W : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I] [Field K]
    {A A' : Mat (Axes T I) K} {α : I → ℤ} {B : Numeric.Tree T W}
    {y y' : Numeric.Face T I K} {F Q : Chart T I K}
    {X Y Z : Store (Axes T I) K} {L J G : Square T I K}
    {D : Distance.MatrixD (Axes T I) W}
    {N M u R τ fee g n : ℕ} {data : Data T I} {q : Cap}
    {t : Finset T} {d : Finset I}

structure Controller (T I K : Type) where
  terminals : Axis T
  pairs : Axis I
  axes : Axis (Axes T I)
  kernel : MM.Kernels
  positive : Handler T I K
  side : Side T I K

variable [DecidableEq K] {c : Controller T I K} {x x' : Band T I K}
  {k j l p z : ℕ} {w : MM.Kernels} {s : Ask T I K} {τ₁ : ℕ}

structure Budget (c : Controller T I K) (data : Data T I) (N R τ τ₁ fee : ℕ) : Prop where
  positive : 0 < N
  terms : c.terminals.len ≤ N
  count : c.pairs.len ≤ N
  width : c.axes.len ≤ N
  room : N ≤ data.M^2
  enough : 500*N ≤ fee
  changes : ∃ κ ≤ fee, Handles c.positive N data.M R τ κ
  search : ∃ κ ≤ fee, Side.Valid c.side c.positive data N R τ₁ κ
  pivot : ∃ κ ≤ fee, Pivots (K:=K) c.axes c.kernel data.M κ

def openBand (x : Packet T I K) := do
  let y ← Pulse.fst x
  let z ← Pulse.snd x
  let o ← Pulse.fst z
  Pulse.join y o

def readTree (x : Band T I K) := do
  let y ← Pulse.fst x
  let z ← Pulse.ref y.snap
  Pulse.ref z.tree

def attach (x : Band T I K) (C : Cargo T I K) := do
  let y ← Pulse.fst x
  let z ← Pulse.snd x
  let a ← Pulse.join z C
  Pulse.join y a

def ship (y : Numeric.Face T I K) (X : Store (Axes T I) K) (L : Square T I K)
    (C : Cargo T I K) := packet y X (table y.chart L) C

theorem opened (x : Packet T I K) : (openBand x).Ensures (· = x.band) 13 := ⟨rfl,le_rfl⟩
theorem loaded (x : Band T I K) : (readTree x).Ensures (· = x.1.snap.tree) 6 := ⟨rfl,le_rfl⟩
theorem attached (x : Band T I K) (C : Cargo T I K) :
    (attach x C).Ensures (· = (x.1,x.2,C)) 15 := ⟨rfl,le_rfl⟩

theorem fund_split (s : Side T I K) (M R τ τ₁ : ℕ) (X : Store (Axes T I) K) (C : Cargo T I K) :
    funds s M R (τ+τ₁) X C = charge M R τ X + funds s M R τ₁ X C := by
  rw [funds,funds,charge,add_mul,add_assoc];rfl

theorem shift_safe (h : Global.Shift M X Y 0) (R τ₁ : ℕ) : charge M R τ₁ Y ≤ charge M R τ₁ X := by
  have e := Meter.credit_nonneg (M^2) R (le_refl (0:ℤ)) h
  simp only [Meter.credit,mul_zero,add_zero,sub_nonneg] at e
  exact Nat.mul_le_mul_left _ (Int.toNat_le_toNat e)

namespace Budget

variable (h : Budget c data N R τ τ₁ fee)
include h

theorem pos : 0 < fee := by have := h.positive; have := h.enough; omega
theorem len : Fintype.card T ≤ data.M^2 :=
  c.terminals.length_eq.symm.le.trans (h.terms.trans h.room)

theorem deterministic : c.side.locate.Deterministic := by
  obtain ⟨_,_,u⟩ := h.search
  exact u.deterministic

theorem watch_time (α₀ : I → ℤ) (v : Numeric.Valid A α₀ B y)
    (fresh : ∀ i, (y.marks i).seen = none) (X : Store (Axes T I) K) (G : Square T I K) :
    (execute c.axes c.pairs α₀ c.positive.watch (watch c.pairs) (raw y X G)).time ≤
      fee + (request c.positive.watch X G y (y.watch univ)).time := by
  have b := execute_time c.axes c.pairs c.positive.watch v (watch_val c.pairs fresh) X G
  refine b.trans (Nat.add_le_add_right ?_ _)
  have := Marked.watch_time c.pairs y
  have := h.positive
  have := h.enough
  have := h.count
  have := h.width
  omega

theorem exchange_time (v : Numeric.Valid A α B y)
    (X : Store (Axes T I) K) (G : Square T I K) (A' : Mat (Axes T I) K)
    (t : Finset T) (d : Finset I) :
    let f := move c.positive A' t d
    (execute c.axes c.pairs α f (change c.terminals c.pairs A' t d) (raw y X G)).time ≤
      fee + (request f X G y (y.markedPivot A' t d)).time := by
  have b := execute_time c.axes c.pairs (move c.positive A' t d) v
    (change_val c.terminals c.pairs A' t d y) X G
  refine b.trans (Nat.add_le_add_right ?_ _)
  have := change_time c.terminals c.pairs A' t d y
  have := h.positive
  have := h.enough
  have := h.terms
  have := h.count
  have := h.width
  omega

end Budget

end
end FastLDMI.Global.Marked
