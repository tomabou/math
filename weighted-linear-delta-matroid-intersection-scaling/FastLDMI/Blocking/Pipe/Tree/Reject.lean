import FastLDMI.Blocking.Pipe.Tree.Protect

/-! Misses propagate as a support containment certificate. -/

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

variable {J : Finset (Fin N)}

namespace Agenda

theorem scene (a : Agenda g A B k p q S ll b z₀ f) (z : View s S ll b f.columns) :
    Scene s S ll b f.finish.date f.columns p :=
  ⟨a.start.placed,a.start.physical,a.le,a.finish.le,z,a.manifest⟩

theorem last (a : Agenda g A B k p q S ll b z₀ f) (z : View s S ll b f.columns) :
    Scene s S f.finish.path f.finish.date f.finish.date
      (f.finish.path.map (fun X => Record.retire X N)) p := by
  induction a with
  | stop h => exact ⟨h.placed,h.physical,le_rfl,h.le,z,.base h.placed h.le⟩
  | grow d _ ih => exact ih ((z.remove d.start.placed).push d.fresh)
  | leaf h _ _ ih => exact ih (z.remove h.placed).skip

theorem rejected (a : Agenda g A B k p q S ll b z₀ f) (z : View s S ll b f.columns)
    (r : Tracked s S J f.finish.table) (m : Missed s S J f.finish.table f.claims) :
    Protect g A S (zones ll) (zones f.finish.path) := by
  induction a with
  | stop => exact .refl ..
  | grow d _ ih =>
    rw [← d.same]
    exact ih ((z.remove d.start.placed).push d.fresh) r m
  | @leaf l X t w u v f h e a ih =>
    have y := meeting h e z a
    exact (y.miss r (m _ (.head _))).trans (ih y.visit.later.active r
      (fun r h => m _ (.tail _ h)))

end Agenda

end
end FastLDMI.Blocking.Tree
