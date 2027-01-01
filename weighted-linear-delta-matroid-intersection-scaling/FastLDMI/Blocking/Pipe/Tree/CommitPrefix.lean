import FastLDMI.Blocking.Pipe.Tree.Commit

/-! The first winning request has a well-formed physical interpretation. -/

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

variable {J : Finset (Fin N)} {ts us : List (Authority N K)}

theorem Agenda.commit (a : Agenda g A B k p q S ll b z₀ f) (z : View s S ll b f.columns)
    (r : Tracked s S J f.finish.table) (m : Missed s S J f.finish.table ts)
    (e : f.claims = ts ++ r₁::us) :
    Committed g A B k p q S ll b s f.finish.table f.finish.date r₁ := by
  induction a generalizing ts with
  | stop => simp [Forecast.empty,Forecast.claims] at e
  | grow d _ ih =>
    exact (ih ((z.remove d.start.placed).push d.fresh) r m e).grow d
  | @leaf l X t w u v f h j a ih =>
    have y := meeting h j z a
    change Trial.ticket ⟨l,u,v,t⟩ :: f.claims = _ at e
    cases ts with
    | nil =>
      obtain ⟨rfl,_⟩ := List.cons.inj e
      have i := leaf_funds l j.size
      exact ⟨rfl,⟨_,_,y,.refl ..⟩,show t+2+reserve l ≤ _ from by omega,le_rfl⟩
    | cons x xs =>
      obtain ⟨rfl,d⟩ := List.cons.inj e
      have u := ih y.visit.later.active r (ts:=xs) (fun _ h => m _ (.tail _ h)) d
      exact u.leaf j.size (y.miss r (m _ (.head _)))

theorem Committed.ticket (a : Committed g A B k p q S ll b s z₀ n r₁) :
    r₁.left = leftLabel r₁.tag.left r₁.tag.date ∧ r₁.right = rightLabel r₁.tag.right r₁.tag.date :=
  ⟨congrArg Ticket.left a.issued,congrArg Ticket.right a.issued⟩

theorem Committed.under (a : Committed g A B k p q S ll b s z₀ n r₁) :
    r₁.tag.date + 2 ≤ n := by
  obtain ⟨_,_,y,_⟩ := a.details
  exact y.visit.later.future

end
end FastLDMI.Blocking.Tree
