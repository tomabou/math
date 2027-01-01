import FastLDMI.Blocking.Pipe.Scalar.PushBounds

/-! No block receives more factors than its number of coordinate positions. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open MM (Result Bound tabulate Mat)
open Control
noncomputable section

namespace Numeric
variable {I X Y V W D K : Type} [Field K] [DecidableEq K] 
    {a b c i j k n t m r δ G C : ℕ}
    {g : Curve.Shape} {x : Curve.Schedule} {s : MM.Seed} {d : Curve.Sizes}

open MM.Schur
namespace Power
variable {N q L M α β : ℕ} {θ : MM.Kernels} {ε σ τ ξ η : ℝ}

open Mosaic
open Physical (Stroke)
namespace Wall
variable {ℓ z : ℕ} {l : Mosaic.Layout n ℓ N} {j' j'' : Fin ℓ} {u v : Fin N} {i₀ i₁ : Fin n}
  {w : Fin N → K} {xs : List (Physical.Stroke N K)}
variable {x : Data ℓ N K}

variable {f : Fin k → Fin N} {a : Rect K N k} {b : Rect K k N}
    {is : List (Fin k)} {mask₀ : Flags N}

theorem lane_room (l : Mosaic.Layout n ℓ N) (h : Function.Injective f) (p : Fin ℓ)
    (U : Finset (Fin k)) :
    (U.filter (fun i => l.block (f i) = p)).card ≤ n := by
  refine le_trans (b:=(univ : Finset (Fin n)).card) ?_ (by simp)
  refine card_le_card_of_injOn (fun i => l.index (f i))
    (fun _ _ => by simp) ?_
  intro i a j b e
  have w := (mem_filter.mp a).2
  have y := (mem_filter.mp b).2
  apply h
  change l.index (f i) = l.index (f j) at e
  rw [← l.site_pair (f i),w,e,←y,l.site_pair]

theorem extend_depth (l : Mosaic.Layout n ℓ N) (h : Function.Injective f)
    (w : height x n) (a : Rect K N k) (b : Rect K k N) (u : is.Nodup) :
    height (extend l f a b x is).value (2*n) := by
  intro p
  rw [(extend_bounds l x f a b u).2.1]
  have t := w p
  have y := lane_room l h p is.toFinset
  omega

def amend (l : Mosaic.Layout n ℓ N) (θ : MM.Kernels) (z : ℕ) (x : Data ℓ N K)
    (f : Fin k → Fin N) (a : Rect K N k) (b : Rect K k N) :=
  let p := Activation.lane k true
  let y := extend l f a b x p.value
  let r := settle l θ z y.value
  Result.mk r.value (callWith 2+p.cost+callWith 6+y.cost+callWith 4+r.cost+produce 1)

theorem amend_ok (v : Permit θ N q C) (l : Mosaic.Layout n ℓ N) (h : Function.Injective f)
    (d : height x n) (g : n*n ≤ L + N*q*z) (a : Rect K N k) (b : Rect K k N) :
    height (amend l θ z x f a b).value z ∧
    ∀ j i, l.block j = l.block i →
      cell l (amend l θ z x f a b).value j i = cell l x j i +
        ∑ v, change l f a b j i v := by
  have y := extend_depth l h d a b (List.nodup_finRange k)
  obtain ⟨e,m,_⟩ := settle_spec v l y g
  refine ⟨m,fun j i r => ?_⟩
  have u : (List.finRange k).toFinset = univ := by ext; simp
  exact (e _ _ r).trans (by rw [extend_cell _ _ _ _ _ (List.nodup_finRange k),u])

end Wall

end Power

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
