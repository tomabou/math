import FastLDMI.Global.High
import FastLDMI.Rise.Crown
import FastLDMI.Repair.Location

/-! # Exact interface for the marked pivot, positive repricing and bounded search -/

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

abbrev State (T I K : Type) := Store (Axes T I) K × Square T I K
abbrev Pay (T I : Type) := Axes T I → ℤ

/-- All inputs are handles to runtime arrays and masks. -/
structure Handler (T I K : Type) where
  watch : Store (Axes T I) K → Square T I K → Mat (Axes T I) K → Finset T →
    Pay T I → Pay T I → Pulse (State T I K)
  exchange : Store (Axes T I) K → Square T I K → Mat (Axes T I) K → Finset T →
    Pay T I → Mat (Axes T I) K → Finset T → Finset I → Pay T I → Pulse (State T I K)

abbrev Search (T I K : Type) :=
  Task (Store (Axes T I) K × Square T I K × Finset T × ℕ × ℕ)
    (Option (Finset T × Finset I × ℕ))

structure Prepared (M R : ℕ) (F : Chart T I K) (X : Store (Axes T I) K)
    (L : Square T I K) : Prop where
  alt : Alt F.mat
  nonneg : F.nonneg
  forest : Forest (plant F) All X L
  normal : Tier.Normal (allRows T I) .empty All X
  matched : Matched F X.q
  bound : Bounded M R X

def table (F : Chart T I K) (L : Square T I K) :=
  Table.inBasis L (-(plant F).mat)

structure RiseStep (F Q : Chart T I K) (X Y : Store (Axes T I) K)
    (L J : Square T I K) : Prop where
  repair : Rise.Repaired id All (plant F) (plant Q) X Y L J
  roots : ∀ i, X.m (Y.m i) = X.m i
  single : ∀ i, (plant F).mate i = i → Y.q i = X.q i

structure Paid (M R τ : ℕ) (X : Store (Axes T I) K) (Q : Chart T I K)
    (J : Square T I K) (p : Pulse (State T I K)) (cost : ℕ) : Prop where
  matrix : p.val.2 = table Q J
  normal : Tier.Normal (allRows T I) .empty All p.val.1
  shift : Global.Shift M X p.val.1 0
  elapsed : p.time + charge M R τ p.val.1 ≤ charge M R τ X + cost

structure Handles (h : Handler T I K) (N M R τ fee : ℕ) : Prop where
  watch : ∀ {y : Numeric.Face T I K} {X L}, Prepared M R y.chart X L →
    128*M < y.chart.live.card → (∀ i, (y.marks i).seen = none) →
    let Q := (y.watch univ).chart
    let p := h.watch X (table y.chart L) y.chart.mat y.chart.live
      (plant y.chart).pay (plant Q).pay
    ∃ J, RiseStep y.chart Q X p.val.1 L J ∧ Paid M R τ X Q J p (fee*N)
  exchange : ∀ {y : Numeric.Face T I K} {X L t d A}, Prepared M R y.chart X L →
    Chart.Seen y.marks y.origin → (∀ e, y.chart.tight ∅ e → e = ∅) →
    y.chart.Step t d A → y.chart.saturated t d → 0 < t.card →
    let F := y.chart.forward A t d 0
    let Q := (y.markedPivot A t d).chart
    let p := h.exchange X (table y.chart L) y.chart.mat y.chart.live
      (plant y.chart).pay A t d (plant Q).pay
    ∃ Z H J, Assembled (plant y.chart) (plant F) (axes t d) X.toBed Z L H ∧
      RiseStep F Q Z p.val.1 H J ∧ Paid M R τ X Q J p (fee*(M+t.card+d.card))

structure Finds (s : Search T I K) (data : Data T I) (R fee : ℕ) : Prop where
  deterministic : s.Deterministic
  one : ∀ {F : Chart T I K} {X L}, Prepared data.M R F X L →
    (∀ e, F.tight ∅ e → e = ∅) → ∀ q : Cap, q.goal ≤ data.M^2 →
    let input := (X,table F L,F.live,q.goal,Chart.capBound data q)
    (Task.Under s input none (fee*(data.M*q.root)) ∧ F.stopped) ∨
      ∃ t d g, Task.Under s input (some (t,d,g)) (fee*(data.M*q.root+t.card+d.card)) ∧
        F.tight t d ∧ F.saturated t d ∧ t.card = 2*g ∧ 0 < g ∧ g ≤ q.goal ∧
        (g < q.goal → F.exhaustedAt t d (Chart.capBound data q))

end
end FastLDMI.Global.Marked
