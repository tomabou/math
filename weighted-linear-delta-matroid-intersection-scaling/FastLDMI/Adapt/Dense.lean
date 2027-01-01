import FastLDMI.Adapt.Layer
import FastLDMI.ScalingDigits

/-!
# Divide-and-conquer adaptive normalization

Only two rectangular products are used at a non-leaf interval.
All other copies here are copies of scalar indices or row references.
-/

namespace FastLDMI.Adapt

open Matrix Finset LDMI Polar Polar.Frontier MM MM.Schur TimeSplit Sweep
open scoped Matrix
noncomputable section

variable {cutoff : Bool}
variable {K : Type} [Field K] {m n k r p H u M N : ℕ} {d : Bank} {C ε : ℝ}
  {i j b : Fin n} {t s : Fin k} {f g x y : Fin n → K}
  {q : Fin n → ℤ} {ℓ : Fin k → ℤ} {Z : Zones k n}
  {X Y V : Rect K k n}
variable {a : Stage K n} {w v : Fin k → Stage K n} {o : Output K k n}

variable [DecidableEq K]

def leaf (cutoff : Bool) (hn : 0 < n) {k : ℕ} (X : Rect K k n) (Z : Zones k n)
    (ℓ : Fin k → ℤ) (q : Fin n → ℤ) : Result (Layer K k n) :=
  match k with
  | 0 => ⟨emptyLayer K q,1+1+1+1+2+2⟩
  | j+1 =>
    let v := normalize cutoff hn (X 0) q (Z 0) (ℓ 0)
    let a := tabulate (Bound.given (j+1)) fun _ => ⟨v.value.1,1⟩
    let f := tabulate (Bound.given (j+1)) fun _ => tabulate (Bound.given n) fun i =>
      ⟨-v.value.1.rho i,1+1+2+1⟩
    ⟨⟨⟨a.value,v.value.2⟩,of f.value⟩,
      1+1+2+2+2+v.cost+1+a.cost+1+f.cost+1+2+2⟩

theorem leaf_spec (cutoff : Bool) (hn : 0 < n) (z : Nonzero X) (h : k ≤ 1)
    (Z : Zones k n) (ℓ : Fin k → ℤ) (q : Fin n → ℤ) :
    Layer.Valid cutoff X Z ℓ q (leaf cutoff hn X Z ℓ q).value ∧ (leaf cutoff hn X Z ℓ q).cost ≤ 192*n := by
  cases k with
  | zero =>
    simp only [leaf]
    exact ⟨empty_valid cutoff X Z ℓ q,by omega⟩
  | succ k =>
    obtain rfl : k = 0 := by omega
    obtain ⟨x,y,w⟩ := normalize_spec cutoff hn q (z 0) (Z 0) (ℓ 0)
    simp only [leaf,tabulate_uniform]
    refine ⟨single_valid x y,?_⟩
    unfold loopCost
    omega

def unify (k : ℕ) (l : Fin (early k) → Stage K n) (r₁ : Fin (late k) → Stage K n) :=
  tabulate (Bound.given k) fun i => ⟨merge l r₁ i,1+1+1+1+1+1+1⟩

omit [Field K] [DecidableEq K] in
theorem unify_eq (k : ℕ) (l : Fin (early k) → Stage K n) (r₁ : Fin (late k) → Stage K n) :
    unify k l r₁ = ⟨merge (k:=k) l r₁,loopCost k 7⟩ := by
  simp only [unify,tabulate_uniform]

def dense (cutoff : Bool) (d : Bank) (hn : 0 < n) {k : ℕ} (X : Rect K k n) (Z : Zones k n)
    (ℓ : Fin k → ℤ) (q : Fin n → ℤ) : Result (Layer K k n) :=
  if h : 1 < k then
    let x := Sweep.select (.left k) X
    let y := Sweep.select (.right k) X
    let v := Sweep.select (.left k) Z
    let w := Sweep.select (.right k) Z
    let p := Sweep.select (.left k) ℓ
    let s := Sweep.select (.right k) ℓ
    let l := dense cutoff d hn (of x.value) v.value p.value q
    let a := spreadRun d l.value.out.step l.value.factor (of y.value)
    let r := dense cutoff d hn a.value w.value s.value l.value.out.final
    let b := spreadRun d r.value.out.step r.value.factor l.value.factor
    let t := stackRun (k:=k) b.value r.value.factor
    let z := unify k l.value.out.step r.value.out.step
    ⟨⟨⟨z.value,r.value.out.final⟩,t.value⟩,
      6+x.cost+1+y.cost+1+v.cost+1+w.cost+1+p.cost+1+s.cost+1+
      4+l.cost+1+5+a.cost+1+5+r.cost+1+5+b.cost+1+3+t.cost+1+4+z.cost+1+2+2+2⟩
  else
    let v := leaf cutoff hn X Z ℓ q
    ⟨v.value,1+1+1+4+v.cost⟩
termination_by k
decreasing_by
  · exact early_lt h
  · exact late_lt h

def mergeCost (d : Bank) (K : Type) [Field K] (n k : ℕ) :=
  let a := loopCost (early k) 5
  let b := loopCost (late k) 5
  6+a+1+b+1+a+1+b+1+a+1+b+1+4+1+5+spreadCost d K (early k) (late k) n+
    1+5+1+5+spreadCost d K (late k) (early k) n+1+3+loopCost k 7+1+4+loopCost k 7+1+2+2+2

theorem dense_split (cutoff : Bool) (g : d.Good) (hn : 0 < n) (h : 1 < k) (X : Rect K k n)
    (Z : Zones k n) (ℓ : Fin k → ℤ) (q : Fin n → ℤ) :
    dense cutoff d hn X Z ℓ q =
      let l := dense cutoff d hn (draw X (before k)) (Z ∘ before k) (ℓ ∘ before k) q
      let r := dense cutoff d hn (carry X l.value) (Z ∘ after k) (ℓ ∘ after k) l.value.out.final
      ⟨combine (k:=k) l.value r.value,mergeCost d K n k + (l.cost + r.cost)⟩ := by
  rw [dense,dif_pos h]
  simp only [Sweep.select_eq,spread_eq g,Sweep.stack_eq,unify_eq]
  congr 1
  have eq {p : ℕ} (f : Fin p → Fin k) : draw X f = of (X ∘ f) := rfl
  simp only [mergeCost,carry,eq]
  omega

end
end FastLDMI.Adapt
