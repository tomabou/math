import FastLDMI.Global.Marked.Pivot

/-! # Metered query, installation and maintenance of the auxiliary table -/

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



abbrev Answer (T I : Type) := Option (Finset T × Finset I × ℕ)
abbrev Ask (T I K : Type) :=
  Task (Store (Axes T I) K × Cargo T I K × Finset T × ℕ × ℕ) (Answer T I)

structure Side (T I K : Type) where
  install : Store (Axes T I) K → Mat (Axes T I) K → Pulse (Cargo T I K)
  next : Store (Axes T I) K → Finset T → Finset I → Cargo T I K → Pulse (Cargo T I K)
  update : Finset T → Store (Axes T I) K → Cargo T I K → Pulse (Cargo T I K)
  locate : Ask T I K
  resident : Chart T I K → Store (Axes T I) K → Cargo T I K → Prop
  balance : Cargo T I K → ℕ

def Side.ready (s : Side T I K) (M : ℕ) (y : Numeric.Face T I K)
    (X : Store (Axes T I) K) (C : Cargo T I K) :=
  (Nonempty I ∧ Fresh y ∧ C = none) ∨
  (Strict y ∧ (128*M < y.chart.live.card → s.resident y.chart X C))

def funds (s : Side T I K) (M R τ : ℕ) (X : Store (Axes T I) K) (C : Cargo T I K) :=
  charge M R τ X + s.balance C

structure Side.Valid (s : Side T I K) (h : Handler T I K) (data : Data T I)
    (N R τ fee : ℕ) : Prop where
  deterministic : s.locate.Deterministic
  zero : s.balance none = 0
  idle : ∀ l Y, (s.update l Y none).Ensures (· = none) (fee*data.M)
  install : ∀ {F : Chart T I K} {X L}, Prepared data.M R F X L →
    (∀ e, F.tight ∅ e → e = ∅) →
    let p := s.install X F.mat
    s.resident F X p.val ∧ p.time + s.balance p.val ≤ fee*N
  one : ∀ {F : Chart T I K} {X L C}, Prepared data.M R F X L → s.resident F X C →
    (∀ e, F.tight ∅ e → e = ∅) → ∀ q : Cap, q.goal ≤ data.M^2 →
    let input := (X,C,F.live,q.goal,Chart.capBound data q)
    (Task.Under s.locate input none (fee*(data.M*q.root)) ∧ F.stopped) ∨
      ∃ t d g, Task.Under s.locate input (some (t,d,g)) (fee*(data.M*q.root+t.card+d.card)) ∧
        F.tight t d ∧ F.saturated t d ∧ t.card = 2*g ∧ 0 < g ∧ g ≤ q.goal ∧
        (g < q.goal → F.exhaustedAt t d (Chart.capBound data q))
  next : ∀ {y : Numeric.Face T I K} {X L t d A C J}, Prepared data.M R y.chart X L →
    s.resident y.chart X C → (∀ e, y.chart.tight ∅ e → e = ∅) →
    y.chart.Step t d A → y.chart.saturated t d →
    let Q := (y.markedPivot A t d).chart
    let Y := (h.exchange X (table y.chart L) y.chart.mat y.chart.live
      (plant y.chart).pay A t d (plant Q).pay).val.1
    let p := s.next Y t d C
    Prepared data.M R Q Y J →
      s.resident Q Y p.val ∧ p.time + funds s data.M R τ Y p.val ≤
        funds s data.M R τ X C + fee*(data.M+t.card+d.card)
  update : ∀ {F Q : Chart T I K} {X Y L J C},
    F.mat = Q.mat → (∀ e, F.tight ∅ e → e = ∅) → (∀ e, Q.tight ∅ e → e = ∅) →
    (128*data.M < F.live.card → Prepared data.M R F X L ∧
      Prepared data.M (R+2) Q Y J ∧ s.resident F X C) →
    (∀ i, Finder.Path.Loss 4 (Finder.Path.path univ X i) (Finder.Path.path univ Y i)) →
    let p := s.update F.live Y C
    (128*data.M < F.live.card → s.resident Q Y p.val) ∧
      p.time + s.balance p.val ≤ s.balance C + fee*data.M

end
end FastLDMI.Global.Marked
