import FastLDMI.Blocking.Pipe.Tree.Identifiers

/-! Both slots of every test are among this period's new identifiers. -/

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

theorem Agenda.reported (a : Agenda g A B k p q S ll b z₀ f)
    (h : r₁ ∈ f.claims) :
    b ≤ r₁.left.val ∧ r₁.left.val < f.finish.date ∧
    b ≤ r₁.right.val ∧ r₁.right.val < f.finish.date := by
  induction a with
  | stop => simp [Forecast.empty,Forecast.claims] at h
  | grow _ _ ih =>
    obtain ⟨u,v,w,y⟩ := ih h
    exact ⟨(Nat.le_add_right ..).trans u,v,(Nat.le_add_right ..).trans w,y⟩
  | @leaf l X t z u v f d j a ih =>
    change r₁ ∈ Trial.ticket ⟨l,u,v,t⟩ :: f.claims at h
    rcases List.mem_cons.mp h with y|y
    · subst r₁
      have h := a.le
      have e := a.finish.le
      simp only [Trial.ticket,stampAt,dif_pos (by omega : t < N),
        dif_pos (by omega : t+1 < N),Forecast.post]
      omega
    obtain ⟨u,v,w,y⟩ := ih y
    exact ⟨(Nat.le_add_right ..).trans u,v,(Nat.le_add_right ..).trans w,y⟩

theorem Agenda.posted (a : Agenda g A B k p q S ll b z₀ f) (x : c ≤ b) :
    Ticket.covered f.claims (ids N c f.finish.date).value := by
  intro r h
  obtain ⟨w,m,y,u⟩ := a.reported h
  rw [mem_ids (x.trans a.le) a.finish.le,mem_ids (x.trans a.le) a.finish.le]
  exact ⟨⟨x.trans w,m⟩,x.trans y,u⟩

theorem Agenda.orders (a : Agenda g A B k p q S ll b z₀ f) :
    b + f.claims.length ≤ f.finish.date := by
  induction a with
  | stop => simp [Forecast.empty,Forecast.claims]
  | grow _ _ ih => exact (Nat.add_le_add_right (Nat.le_add_right ..) _).trans ih
  | @leaf l X t z u v f d j a ih =>
    change t + (_ :: f.claims).length ≤ f.finish.date
    rw [List.length_cons]
    omega

end
end FastLDMI.Blocking.Tree
