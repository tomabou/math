import FastLDMI.Tier.Readings.Desk

/-! # Invariant for an initial segment of the old branch list -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Readings
open Polar Bundle Arbor Motion Port Sectional Traverse Expose WeakPrice Balance Chronology Pulse
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
  [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
  {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
  {X A B : Matrix V V K} {x y : Traverse.State V K} {c d : V → Prop} {h i j : V}
  {q : V → ℤ} {e : U → V} {C D J : Finset V}
  {m n a b s R : ℕ} {δ l : ℤ} {s₀ : Traverse.Entry V K}
  {v : Axis V} {u : Store V K} {z : Traverse.View V K} {f : V → K}
  {r t : Balance.Moment V} {j₀ : Balance.Cut V} {E : List (Balance.Cut V)}
  {σ τ₀ : V → V} {p : V → ℤ} {w : ℕ → Point V K} {G H : Point V K}
  {O : Matrix V V K} {c₀ : V → Twig V K} {u₀ : Bed V K} {es : List (Traverse.Entry V K)}
  {g k τ : V → V} {T : Balance.Agenda V} {ξ : WeakPrice.Base V K}


variable {b₀ b₁ : Booklet V K}
  {χ : V → List V} {ds : List V} {T₀ : Agenda V}

variable {b₂ b₃ : Desk V K}

structure Current (s : ℕ) (P : Book V K) (y : Traverse.State V K) (M : Polar.Change V K)
    (es : List (Traverse.Entry V K)) (x : Traverse.State V K) (L : Polar.Change V K)
    (A X : Matrix V V K) (b : Desk V K) : Prop where
  summary : Summary s P y M es x L A X
  ledger : Ledger s P.mate y X b.book b.cuts (endPoint x A)
  sparse : Sparse es b.columns A
  nodup : b.book.pool.Nodup
  room : count x.m ≤ (Chronology.seats P.mate).card + b.book.pool.length
  cap : b.cuts.choices.length + count x.m ≤ 2*Fintype.card V + es.length

namespace Current
variable (z₀ : Current s P y M es x L A X b₂)
include z₀

theorem rank_eq : rank b₂.cuts = count x.m := by
  rw [Chronology.rank,z₀.ledger.last.labels];rfl


end Current

variable (u₁ : Current s P y M es (descend x h l z) (splice x.m h L N) A X b₂)
  (o : Opens s a b P x L h l z N)
include u₁ o

theorem spare : ∃ i ds, b₂.book.pool = i::ds := by
  have p := seats_count o.price.last
  have d : count x.m < count (descend x h l z).m := o.opened.progress
  have t := u₁.room
  cases q : b₂.book.pool with
  | nil => rw [q,List.length_nil] at t;omega
  | cons i ds => exact ⟨i,ds,rfl⟩

theorem enough (p : b₂.book.pool = i::ds) :
    count x.m ≤ (Chronology.seats P.mate).card + ds.length := by
  have d : count x.m < count (descend x h l z).m := o.opened.progress
  have t := u₁.room
  rw [p,List.length_cons] at t
  omega

theorem gather (w : Traverse.Valid (policy s) (descend x h l z) n R) (v : Axis V) :
    let e := write x h l z
    let T := (Chronology.gather v e.item.scope e.origin b₂.cuts).val
    Gathered s P.mate y (extra A e X) A (descend x h l z).m x.m h (descend x h l z).q
      b₂.book T ∧ T.choices.length + count x.m ≤ 2*Fintype.card V + es.length := by
  have z₀ := u₁.ledger.extend (combine o.border u₁.summary.track.aligned u₁.summary.aligned)
  have b₀ := new_bridge o w u₁.summary
  obtain ⟨d,t⟩ := gather_ok z₀ b₀ v (support x h l z)
  rw [d.rank_eq,u₁.rank_eq] at t
  dsimp only
  rw [o.hub]
  exact ⟨d,t.trans u₁.cap⟩
end
end FastLDMI.Tier.Readings
