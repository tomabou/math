import FastLDMI.Blocking.Pipe.Tree.Retire

/-! Any speculative call creates disjoint slot intervals within the physical capacity. -/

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

theorem Agenda.manifest (y : Agenda g A B k p q S ll b z₀ f) :
    Manifest p ll b f.finish.date f.columns := by
  induction y with
  | stop z => exact Manifest.base z.placed z.le
  | grow d r ih => exact ih.retire d.start.placed d.fresh ((Nat.le_add_right ..).trans r.le)
  | @leaf l X b z u v w a _ r ih =>
    have d := ih.ask (a.placed.sublist (List.sublist_append_left ..)) r.le u v
    simpa only [List.append_nil] using (show Manifest p (l++[X]) b _ _ from (Manifest.retire (rr:=[]) (by rw [List.append_nil];exact d) a.placed (Placed.nil (le_refl b)) ((Nat.le_add_right ..).trans r.le)))

theorem Agenda.spent (y : Agenda g A B k p q S ll b z₀ f) :
    f.finish.date + reserve f.finish.path ≤ b + reserve ll := by
  induction y with
  | stop => exact le_rfl
  | grow d _ ih =>
    have h := d.total
    exact ih.trans (by omega)
  | @leaf l X b z u v w a e r ih =>
    have h := leaf_funds l e.size
    exact ih.trans (by omega)

theorem Agenda.cap (y : Agenda g A B k p q S ll b z₀ f) :
    (f.columns.map Record.width).sum ≤ mass ll + (f.finish.date-b) := by
  induction y with
  | stop => simp [Forecast.columns,Forecast.empty,Record.width,mass,Function.comp_def]
  | grow d r ih =>
    simp only [Forecast.columns,Forecast.prepend,List.cons_append,List.map_cons,List.sum_cons,Record.width] at ih ⊢
    have j := d.save
    have h := r.le
    have a := r.start.stock.summary r.start.chain
    have m := d.start.stock.summary d.start.chain
    rw [d.same] at a
    omega
  | @leaf l X b z u v w a e r ih =>
    have j := r.le
    simp only [Forecast.columns,Forecast.post,List.cons_append,List.map_cons,List.sum_cons,
      Record.width,mass_app,mass_cons,mass_nil,e.size] at ih ⊢
    omega

end
end FastLDMI.Blocking.Tree
