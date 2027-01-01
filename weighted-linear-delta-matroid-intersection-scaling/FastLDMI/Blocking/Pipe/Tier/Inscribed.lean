import FastLDMI.Blocking.Pipe.Tier.Attached

/-! Update the explicit zone records and restore all certificates. -/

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
variable {V D₁ D₂ : Finset (Fin N)} {z₄ : Physical N K}
  {sheet : Sheet N} {items : List (Record N K)}

variable (d₀ : Drawn g A S ll X u v F l₀ r₀ P i j)
  (w : Region g A S (zones (ll++[X])) s V)
  (τ : Turn A s V (occupied ll S P u v i j) p q z₀ z₁ pkt)
namespace Carry
include d₀ w τ

theorem installed (o : Placed p b ll) (y : b ≤ N)
    (h : Stock g A B k p z₀ ll)
    (α : Work.Refreshed s axis θ g A B k p q b r C (occupied ll S P u v i j) pkt z₁
      (demands P ll) rr B₂ b₂ z₂ t) (R : Finset (Fin N)) :
    Stock g (Patch.corrected A pkt) B₂ k p z₂ (Tree.retained R P ll ++ rr) := by
  have e := d₀.chain
  rw [sites_bands] at e
  have u := keep d₀ w τ h
  have l := o.sublist (idle_sublist P ll)
  have v := u.extend l y α.extend
  have x := v.rework (B₁:=B₂) (fun Y m => α.stays _ (o.idle_job e m))
  exact (x.subset (awake_sublist R _).subset).append α.stock


theorem restored (m : Meeting sheet S ll b n p items u v g A B k q z₀ X)
    (e : Route.Dual F S P l₀ r₀ Z)
    (h : R = livePart F Z S P ll)
    (α : Work.Refreshed s axis θ g A B k p q n r C (occupied ll S P u v i j) pkt z₁
      (demands P ll) rr B₂ b₂ z₂ t) (l : b₂ ≤ N) (x : N ≤ 2^k) (q₀ : q ≤ N) :
    Habitat g (Patch.corrected A pkt) B₂ k p q z₂ (S \ P)
      (Tree.retained R P ll ++ rr) b₂ := by
  have y := m.visit.now
  have b := y.placed.widen le_rfl y.future
  have z := rejoin d₀ w τ m.outside e h b y.cap α.phases
  exact ⟨z.clean,z.chain,α.alt,y.below.mono sdiff_subset,
    m.outside.mono sdiff_subset (z.support.sub.trans sdiff_subset),α.array,
    installed d₀ w τ b y.cap m.stock α R,(b.sublist (retained_sub ..)).append α.placed,
    l,x,q₀⟩


end Carry

end
end FastLDMI.Blocking.Tree.Tier
