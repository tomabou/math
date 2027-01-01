import FastLDMI.Blocking.Pipe.Tier.Rewind

/-! Commuting rollback with the speculative DFS and with rebuilding. -/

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
namespace Rewind

theorem project (r : Project axis g B k quota acc y f t)
    (a : Habitat g A B k p q y.table S y.path y.date)
    (e : y.date + reserve y.path ≤ N) (v : (rewind h y.table).Represents B₁) :
    (rewind h f.finish.table).Represents B₁ := by
  induction r with
  | nil | halt => exact v
  | @grow acc ll X b z rr c w t f m _ l u _ ih =>
    simp only at a e v ih
    have i := mass_cost (ll++[X])
    simp only [mass_app,mass_cons,mass_nil] at i
    have d : b+X.size ≤ N := by omega
    obtain ⟨_,_,_,x⟩ := a.split d axis
    obtain ⟨rfl,rfl,rfl,rfl⟩ := x.run.same u
    rw [(pushAll_eq ..).1,←a.top.suits.size] at ih
    exact ih (a.descent x d) (by have := (descent a x l).total;omega)
      (expand x.run x.stock v)
  | @leaf acc ll X b z u v f m _ l _ _ ih =>
    simp only at a e ih
    have c := a.top.minimum
    have d := leaf_funds ll (show X.size=2 by omega)
    exact ih (a.drop (by omega)) (by omega) ‹_›

theorem jobs (r : Work.ReplayJobs s axis g θ k U pkt as₀ B b z₁ ll B₁ b₁ z₂ t₁)
    (d : Stock g A B₃ k p z₃ ll) (a : (rewind h z₁).Represents B₂) :
    (rewind h z₂).Represents B₂ := by
  induction r with
  | nil => exact a
  | cons _ v _ ih =>
    rw [concat_value] at d
    exact ih (fun _ m => d _ (List.mem_append_right _ m))
      (expand v (fun _ m => d _ (List.mem_append_left _ m)) a)


end Rewind

end
end FastLDMI.Blocking.Tree.Tier
