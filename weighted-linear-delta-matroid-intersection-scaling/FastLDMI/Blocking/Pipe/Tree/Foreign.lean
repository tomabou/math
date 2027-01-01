import FastLDMI.Blocking.Pipe.Tree.Scene

/-! Inactive rows cannot contribute to group columns or to a trial at this date. -/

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

theorem contained : domain S ll ⊆ available s := by
  intro i u
  rcases mem_union.mp u with w|w
  · exact cert.active.contains w
  obtain ⟨X,v,h⟩ := label_iff.mp w
  obtain ⟨d,_,a⟩ := cert.row v
  exact (a _ h).2

theorem foreign (h : u ∉ domain S ll) : Quiet s ll b u ∨ b+1 ≤ (s u).row.start := by
  by_cases t : ∃ e ∈ items, e.covers u
  · obtain ⟨e,y,a⟩ := t
    have f : (s u).row.stop = 0 ∨ (s u).row.start = e.beginAt + 1 := by
      rw [cert.active.filled _ y _ a]
      exact e.starts u
    have w (z : (s u).row.stop = 0) : Quiet s ll b u := by
      unfold Quiet
      rw [z]
      exact ⟨Nat.zero_le _,fun _ _ => .inr (Nat.succ_pos _)⟩
    by_cases l : e.beginAt < b
    · obtain ⟨X,m,d,_,rfl⟩ := cert.manifest.prior _ y l
      rcases mem_insert.mp ((retire_covered (cert.limit m) d).mp a) with x|x
      · apply Or.inl
        apply w
        rw [cert.active.filled _ y _ a,show u = X.cap from x,cap_slot (cert.limit m)]
      exact (h (mem_union_right _ (label_iff.mpr ⟨_,m,x⟩))).elim
    exact f.imp w fun v => by omega
  exact .inl (cert.active.absent u (fun a => h (mem_union_left _ a)) (fun _ a e => t ⟨_,a,e⟩))

theorem sparse (v : X ∈ ll) (t : u ∈ X.band.full) {i : Fin N} (h : i ∉ domain S ll) (z : Physical N K) :
    sheetRaw s z u i = 0 := by
  rw [sheet_apply,cert.column v t]
  apply if_neg
  intro a
  change (s i).row.start < X.stamp ∧ X.stamp ≤ (s i).row.stop at a
  have y := X.stamp_le.trans (cert.placed.limits _ v).2
  rcases cert.foreign h with r|r
  · have q := r.2 _ v;omega
  omega

end Scene

end
end FastLDMI.Blocking.Tree
