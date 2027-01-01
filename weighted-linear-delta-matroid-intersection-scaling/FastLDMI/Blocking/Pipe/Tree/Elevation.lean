import FastLDMI.Blocking.Pipe.Tree.SlotTimes

/-! Strict triangularity follows from local comparison of the row opening date and the column timestamp. -/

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

namespace Materialized
variable (cert : Materialized s S items)
include cert

theorem low (m : Manifest p ll b n items) (h : u.val < p) : s u = rest S u := by
  apply cert.untouched
  exact fun e j x => h.not_ge ((m.limits e j).1.trans x.1)

theorem time : (s u).col.time ≤ u.val+1 := by
  by_cases y : ∃ e ∈ items, e.covers u
  · obtain ⟨e,a,d⟩ := y
    rw [cert.filled _ a _ d,e.times d]
    exact Nat.add_le_add_right d.1 _
  rw [cert.untouched _ (fun e a x => y ⟨e,a,x⟩)]
  unfold rest
  split <;> exact Nat.zero_le _

theorem no_open (m : Manifest p ll b n items) (v₀ : Below p S) (h : u ≤ v) :
    ¬opens (s v).row (s u).col := by
  have h' := Fin.le_def.mp h
  intro r
  by_cases y : ∃ e ∈ items, e.covers v
  · obtain ⟨e,a,d⟩ := y
    rw [cert.filled _ a _ d] at r
    rcases e.starts v with l|l
    · exact (r.1.trans_le (r.2.trans_eq l)).not_ge (Nat.zero_le _)
    have q := l.symm.trans_lt r.1
    by_cases t : e.beginAt ≤ u.val
    · have z : e.covers u := ⟨t,h'.trans_lt d.2⟩
      rw [cert.filled e a _ z,e.times z] at q
      exact lt_irrefl _ q
    exact q.not_ge (cert.time.trans (by omega))
  have n : ∀ e ∈ items, ¬e.covers v := fun e a x => y ⟨e,a,x⟩
  rw [cert.untouched v n] at r
  by_cases t : v ∈ S
  · have w := cert.low m (h'.trans_lt (v₀ _ t))
    rw [w] at r
    simp only [rest,if_pos t,opens] at r
    split at r <;> exact (Nat.lt_irrefl 0 r.1)
  simp [rest,t,opens] at r
  omega

end Materialized

end
end FastLDMI.Blocking.Tree
