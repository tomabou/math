import FastLDMI.Blocking.Pipe.Tier.Retouch

/-! No old active group first appears inside a later speculative period. -/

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

def elders (r : ℕ) (ll rr : List (Group N K)) :=
  ∀ X ∈ rr, X.base < r → X ∈ ll

theorem elders.trans (x : elders a ll rr) (y : elders b rr tail) (h : a ≤ b) :
    elders a ll tail :=
  fun X m t => x _ (y _ m (t.trans_le h)) t

theorem older (v : Placed b t rr) : elders b (ll++[X]) (ll++rr) := by
  intro Y m r
  rcases List.mem_append.mp m with h|h
  · exact List.mem_append_left _ h
  exact (r.not_ge (v.limits _ h).1).elim

theorem earlier (ll : List (Group N K)) (X : Group N K) (b : ℕ) :
    elders b (ll++[X]) ll := fun _ m _ => List.mem_append_left _ m

theorem final_elders (r : Agenda g A B k p q S ll b z₀ f) :
    elders b ll f.finish.path := by
  induction r with
  | stop => exact fun _ m _ => m
  | grow d _ ih => exact (older d.fresh).trans ih (Nat.le_add_right ..)
  | @leaf l X b _ _ _ _ _ _ _ ih => exact (earlier l X b).trans ih (Nat.le_add_right ..)

theorem token_elders (r : Agenda g A B k p q S ll b z₀ f) (t : r₁ ∈ f.claims) :
    elders b ll r₁.tag.path := by
  induction r with
  | stop => simp [Forecast.empty,Forecast.claims] at t
  | grow d _ ih => exact (older d.fresh).trans (ih t) (Nat.le_add_right ..)
  | @leaf l X b z u v f _ _ _ ih =>
    change r₁ ∈ (Trial.ticket ⟨l,u,v,b⟩ :: f.claims) at t
    rcases List.mem_cons.mp t with rfl|m
    · exact earlier l X b
    exact (earlier l X b).trans (ih m) (Nat.le_add_right ..)


end Rewind

end
end FastLDMI.Blocking.Tree.Tier
