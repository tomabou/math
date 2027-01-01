import FastLDMI.Window.Lead

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {D : Data V K} {s : State V K} {M : Model D}
  {i j k : V} {P d e : Finset V} {b u v : V ⊕ V → K}

namespace Roster
variable {R : Roster V K} {n : ℕ}
  (p : R.Ready D)

/-!
# Relating a staged scan to the old order

`bucket` records which old rank granted access when the column
was confirmed. The first detected column in this bucket acts as
the representative of the old rank.
-/

def image (R : Roster V K) (s : State V K) : Option V → Option V → K
  | none,none => 1
  | none,some _ => 0
  | some _,none => 0
  | some t,some i => s.readout (R.read i) t

def rep (p : V → V) := Option.map p
def bucket (c : V → ℕ) : Option V → ℕ
  | none => 1
  | some i => c i

structure Stage (R : Roster V K) (s : State V K) (n : ℕ) (c : V → ℕ) (p : V → V) :
    Prop where
  first : 1 ≤ n
  capacity : ∀ t, s.known t → bucket c t ≤ n
  order : ∀ t u, s.known t → s.known u → s.rank t ≤ s.rank u → bucket c t ≤ bucket c u
  grant : ∀ i, 0 < s.stamp i → ∀ j, s.readout (R.read j) i ≠ 0 →
    R.active j ∧ R.stamp j ≤ c i
  live : ∀ j, R.active j → R.stamp j ≤ n → 0 < s.stamp (p j)
  assign : ∀ j, R.active j → R.stamp j ≤ n → c (p j) = R.stamp j
  hit : ∀ j, R.active j → R.stamp j ≤ n → s.readout (R.read j) (p j) ≠ 0
  early : ∀ j, R.active j → R.stamp j ≤ n →
    ∀ t, 0 < s.stamp t → s.readout (R.read j) t ≠ 0 → s.stamp (p j) ≤ s.stamp t

variable {m k : ℕ} {c : V → ℕ} {r : V → V} {b a' : Option V}

def Cut (s : State V K) (c : V → ℕ) (k m : ℕ) :=
  ∀ t, s.known t → (s.rank t ≤ m ↔ bucket c t ≤ k)

namespace Stage
variable (a : R.Stage s n c r)
include a

omit [Fintype V] [DecidableEq V] in
theorem strict {t u : Option V} (v : s.known t) (w : s.known u)
    (z : bucket c t < bucket c u) : s.rank t < s.rank u :=
  lt_of_not_ge fun r => z.not_ge (a.order _ _ w v r)

omit [Fintype V] [DecidableEq V] in
theorem rep_spec (v : Present R.rank n b) :
    s.known (rep r b) ∧ bucket c (rep r b) = R.rank b ∧ R.image s (rep r b) b ≠ 0 := by
  cases b with
  | none => exact ⟨State.known_none _,rfl,one_ne_zero⟩
  | some j => exact ⟨a.live _ v.1 v.2,a.assign _ v.1 v.2,a.hit _ v.1 v.2⟩

omit [Fintype V] [DecidableEq V] in
theorem rep_min (v : Present R.rank n b) (l : s.known a') (h : R.image s a' b ≠ 0) :
    s.rank (rep r b) ≤ s.rank a' := by
  cases b <;> cases a'
  · exact le_rfl
  · exact (h rfl).elim
  · exact (h rfl).elim
  exact a.early _ v.1 v.2 _ l h

omit [Fintype V] [DecidableEq V] in
theorem bucket_min (l : s.known a') (h : R.image s a' b ≠ 0) :
    0 < R.rank b ∧ R.rank b ≤ bucket c a' := by
  cases b <;> cases a'
  · exact ⟨Nat.zero_lt_one,le_rfl⟩
  · exact (h rfl).elim
  · exact (h rfl).elim
  exact a.grant _ l _ h

end Stage

end Roster

end
end FastLDMI.Gliding
