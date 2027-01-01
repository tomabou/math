import FastLDMI.Blocking.Pipe.Tier.Slab

/-! A deterministic wall update from the physical low-rank factors alone. -/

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


namespace Sweep
open Matrix
variable {B : Rect K k N} {A : Rect K N k} {H D G E : Sq K k}
  {i j : Fin N} {p : Fin k} {v : Fin k → K}
  {R : MM.Schur.Report K k k}

variable {mask₀ : Flags k} {is : List (Fin k)} {xs ys : List (Spot N k K)} {x₀ : Spot N k K}

variable {l : Mosaic.Layout n ℓ N} {w : Wall.Data ℓ N K}

def revise (θ : MM.Kernels) (l : Mosaic.Layout n ℓ N) (z : ℕ) (w : Wall.Data ℓ N K)
    (A : Rect K N k) (B : Rect K k N) :=
  let s := sketch θ B
  let h := render θ A B s.value
  let d := Wall.amend l θ z w h.value.labels h.value.front h.value.back
  Result.mk d.value (callWith 2+s.cost+callWith 4+h.cost+fields 3+callWith 7+d.cost+produce 1)

theorem revised (v : Permit θ N q C) (b : 0 < k) (h : k ≤ N)
    (d : Wall.height w n) (g : n*n ≤ L + N*q*z) (l : Mosaic.Layout n ℓ N)
    (A : Rect K N k) (B : Rect K k N) :
    Wall.height (revise θ l z w A B).value z ∧
    ∀ j i, l.block i = l.block j → (∀ c, c < i → (A*B) i c = 0) →
      Wall.cell l (revise θ l z w A B).value j i = Wall.cell l w j i + (A*B) i j := by
  have p : Price θ K k q C := offered v b h
  have x := sketch_ok p B
  simp only [revise,render_eq p x.size]
  obtain ⟨y,a⟩ := Wall.amend_ok v l (inject x A) d g
    (draft A B (sketch θ B).value).front (draft A B (sketch θ B).value).back
  exact ⟨y,fun j i e u => (a j i e.symm).trans (congrArg (_+·) (slab x e u))⟩

theorem revise_price (v : Permit θ N q C) (b : 0 < k) (h : k ≤ N)
    (d : Wall.height w n) (g : n*n ≤ L + N*q*z) (l : Mosaic.Layout n ℓ N)
    (A : Rect K N k) (B : Rect K k N) :
    (revise θ l z w A B).cost + Wall.capital C N q (revise θ l z w A B).value ≤
      Wall.capital C N q w + 2000*C*(ℓ*L) + 6000*C*(N*q*k) := by
  have p : Price θ K k q C := offered v b h
  have x := sketch_ok p B
  have r := Wall.amend_time v l (inject x A) d g
    (draft A B (sketch θ B).value).front (draft A B (sketch θ B).value).back
  have u := Nat.mul_le_mul_left (2300*C*(N*q)) x.size
  have y := sketch_price p h B
  have t := render_cost p x.size h A B
  have a := v.positive
  have j := (Nat.le_mul_of_pos_right N b).trans
    ((Nat.le_mul_of_pos_right _ v.root_pos).trans (Nat.le_mul_of_pos_left _ v.charge))
  simp only [revise,render_eq p x.size,callWith,fields,sendArgs,fetch1,pass1,produce,store1,returnArgs]
  ring_nf at r u y t j ⊢
  omega


end Sweep

end
end FastLDMI.Blocking.Tree.Tier
