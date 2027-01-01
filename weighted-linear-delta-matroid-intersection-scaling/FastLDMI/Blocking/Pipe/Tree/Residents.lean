import FastLDMI.Blocking.Pipe.Tree.ViewStep

/-! Active labels and their chronological bounds in a logical window. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section

variable {K : Type} [Field K] [DecidableEq K]
  {N m n k b c t h j i r q z ℓ C G L M a : ℕ} {x : Curve.Schedule} {d : Curve.Sizes}
  {θ : MM.Kernels} {u v : Fin N} {A B : Sq K N} {S P T R U H : Finset (Fin N)}

variable {X Y : Group N K} {stack list₀ : List (Group N K)}
  {g : Fin N → Fin N} {z₀ z₁ : Physical N K} {p₀ : Fin N → K} {F : TF.Book (Fin N) K n}
  {axis : Axis (Fin N)}

open Group

variable {lo hi p r₀ : ℕ} {D E : List (Zone N K)} {ll rr : List (Group N K)}
  {W : Zone N K} {z₂ : Physical N K}

variable {f f₁ f₂ : Forecast N K} {y y₁ y₂ : Stack N K} {t₀ : Trial N K}
  {quota acc : ℕ} {items : List (Record N K)}

variable {s s' : Sheet N} {e e' : Record N K} {w : ℕ} {r₁ : Authority N K}

def labelsOf (ll : List (Group N K)) : Finset (Fin N) :=
  ll.foldr (fun X w => X.band.via ∪ w) ∅

def domain (S : Finset (Fin N)) (ll : List (Group N K)) := S ∪ labelsOf ll

theorem label_iff : u ∈ labelsOf ll ↔ ∃ X ∈ ll, u ∈ X.band.via := by
  induction ll with
  | nil => simp [labelsOf]
  | cons X l ih =>
    change u ∈ X.band.via ∪ labelsOf l ↔ _
    rw [mem_union,ih]
    simp

theorem label_append (ll rr : List (Group N K)) :
    labelsOf (ll++rr) = labelsOf ll ∪ labelsOf rr := by ext;simp [label_iff,or_and_right,exists_or]

theorem Placed.contains (a : Placed p b ll) (r : b ≤ N)
    (m : X ∈ ll) (h : u ∈ X.band.full) : p ≤ u.val ∧ u.val < b := by
  obtain ⟨l,t⟩ := a.limits X m
  obtain ⟨i,j⟩ := (Group.full (t.trans r) _).mp h
  exact ⟨l.trans i,j.trans_le t⟩

theorem Placed.between (a : Placed p b ll) (r : b ≤ N)
    (m : u ∈ labelsOf ll) : p ≤ u.val ∧ u.val < b := by
  obtain ⟨X,v,n⟩ := label_iff.mp m
  exact a.contains r v (TF.Band.mem n)

theorem Placed.out (a : Placed p b ll) (r : b ≤ N) (s : Below p S)
    (m : X ∈ ll) (h : u ∈ X.band.full) : u ∉ S :=
  fun y => (s _ y).not_ge (a.contains r m h).1

theorem Placed.domain (a : Placed p b ll) (r : b ≤ N)
    (s : Below p S) : Below b (domain S ll) := by
  intro i m
  rcases mem_union.mp m with t|t
  · exact (s _ t).trans_le a.proper
  exact (a.between r t).2

theorem Habitat.remaining (a : Habitat g A B k p q z₀ S ll b) :
    domain S ll \ S = labelsOf ll := by
  rw [domain,union_sdiff_cancel_left]
  exact disjoint_left.mpr fun _ i j => (a.physical _ i).not_ge (a.placed.between a.le j).1

end
end FastLDMI.Blocking.Tree
