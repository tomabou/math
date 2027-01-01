import FastLDMI.Blocking.Pipe.Tree.Foreign

/-! Active prefixes and two boundary columns. -/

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

namespace Scene
variable (cert : Scene s S ll b n items p)
include cert

theorem restricted (z : Physical N K) :
    Prefix (sheetRaw s z) S (available s) (domain S ll) := by
  refine ⟨cert.contained,subset_union_left,?_⟩
  intro r h i v
  obtain ⟨X,d,t⟩ := label_iff.mp ((mem_union.mp (mem_sdiff.mp h).1).resolve_left (mem_sdiff.mp h).2)
  exact cert.sparse d (TF.Band.mem t) (mem_sdiff.mp v).2 z

theorem stamped (h : (s u).col.time = b+1) (z : Physical N K) :
    Blank (available s \ domain S ll) (sheetRaw s z u) := by
  intro i v
  rw [sheet_apply]
  apply if_neg
  intro r
  rw [opens,h] at r
  rcases cert.foreign (mem_sdiff.mp v).2 with e|e
  · have y := e.1;omega
  omega

theorem timeAt (u : Fin N) : u ∈ domain S ll →
    (s u).row.start < b+1 ∧ b ≤ (s u).row.stop := by
  intro w
  rcases mem_union.mp w with v|v
  · rw [cert.active.source _ v];exact ⟨Nat.succ_pos _,cert.le⟩
  obtain ⟨X,v,w⟩ := label_iff.mp v
  obtain ⟨d,w₀,j⟩ := cert.row v
  rw [(j _ w).1]
  exact ⟨(X.stamp_le.trans (cert.placed.limits _ v).2).trans_lt (Nat.lt_succ_self _),w₀⟩

end Scene

end
end FastLDMI.Blocking.Tree
