import FastLDMI.Blocking.Pipe.Tier.Older

/-! Identifying the projected physical product on a surviving chart. -/

namespace FastLDMI.Blocking.Tree.Tier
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

variable {i j : Fin N} {F : Table N K} {l₀ r₀ : Fin N → K}
  {a₀ : RequestArm N K} {as₀ bs₀ : List (RequestArm N K)}
  {xs ys zs : List (Fin N)}

variable {pkt : Physical.Packet K N} {D₀ : Finset (Fin N)} {B₁ B₂ : Sq K N}
  {Z : Table N K}

variable {z₃ : Physical N K} {B₃ : Sq K N} {tail : List (Group N K)} {b₁ b₂ t₁ t₂ : ℕ}

variable {s : Latch (Fin N)}
variable {quota acc : ℕ} {f : Forecast N K} {y : Stack N K} {r₁ : Authority N K}
variable {l : Mosaic.Layout n ℓ N} {table table₀ : Wall.Data ℓ N K}
    {sheet : Sheet N} {items : List (Record N K)}
namespace Ledger
open Front Rewind


theorem physical (v : Scene sheet S ll t c items p) (y : Port S ll i u)
    (m : X ∈ ll) (d : j ∈ X.band.via) (z : X.Stored z₀)
    (e : z₀.Represents B) (w : (rewind h z₀).Represents A) :
    delta (Shadow.top h z₀) (sheet i).row.site (sheet j).col.site = cut A B u X j := by
  rw [y.locate v,v.column m (TF.Band.mem d)]
  exact Shadow.summary e w (z _ (TF.Band.mem d)) _

theorem Current.expose (s : Current l table h a b c A B S ll)
    (v : Scene sheet S ll t c items p) (z : ∀ X ∈ ll, X.Stored z₀)
    (e : z₀.Represents B) (w : (rewind h z₀).Represents A) :
    Shadow.Exact l table h a c sheet (domain S ll) S (Shadow.top h z₀) := by
  refine ⟨?_,?_,s.late,?_⟩
  · intro i r d j y b₀
    obtain ⟨u,x⟩ := port r
    obtain ⟨X,m,o⟩ := label_iff.mp ((mem_union.mp (mem_sdiff.mp y).1).resolve_left
      (mem_sdiff.mp y).2)
    rw [Shadow.active r d y b₀,physical v x m o (z _ m) e w]
    exact (s.read _ m _ o (b₀.trans_le s.ages) _ _ x (d.trans_le s.ages)).symm
  · intro i j f
    by_cases r : i ∈ domain S ll ∧ i.val < a
    · have d : j.val < a := lt_trans f r.2
      by_cases y : j ∈ domain S ll \ S
      · obtain ⟨u,x⟩ := port r.1
        obtain ⟨X,m,o⟩ := label_iff.mp ((mem_union.mp (mem_sdiff.mp y).1).resolve_left
          (mem_sdiff.mp y).2)
        rw [Shadow.active r.1 r.2 y d,physical v x m o (z _ m) e w]
        cases x with
        | source t =>
          have j₁ := (v.placed.limits _ m).1
          have j₂ := ((Group.via (v.limit m) _).mp o).1
          have i₁ := v.below _ t
          unfold stamp at j₂
          omega
        | via t c => exact s.lower _ m _ o _ t _ c r.2 f
      exact Shadow.mute (.inl y)
    exact Shadow.idle (by by_cases m : i ∈ domain S ll
                          · exact .inr (not_lt.mp (fun e => r ⟨m,e⟩))
                          · exact .inl m)
  intro i m
  rcases mem_union.mp m with y|y
  · exact (v.below _ y).trans_le (v.placed.proper.trans v.future)
  obtain ⟨X,m,o⟩ := label_iff.mp y
  exact (((Group.via (v.limit m) _).mp o).2.trans_le (v.placed.limits _ m).2).trans_le v.future


end Ledger

end
end FastLDMI.Blocking.Tree.Tier
