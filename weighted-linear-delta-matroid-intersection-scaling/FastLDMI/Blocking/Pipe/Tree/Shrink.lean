import FastLDMI.Blocking.Pipe.Tree.DomainMask

/-! A reachable mask determines the retained physical groups. Dead groups can be forgotten without clearing cached entries. -/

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

open Mosaic

theorem identical_paths {Z : Table N K} (a : PathSet Z U S R) (b : PathSet Z U S T) : R = T := by
  have refl (J : Finset (Fin N)) : Active.Insertions Z Z S U J U ∅ := by
    refine ⟨Subset.rfl,by simp,?_⟩
    intro i _ j m
    simp only [union_empty] at m
    rw [if_pos m]
  exact Subset.antisymm ((refl _).preserved a b) ((refl _).preserved b a)

theorem Archive.Ready.shrink {c : Archive.Context d K} {m : Archive.State d K}
    {bal : Curve.Balanced d} {J : SetOf d}
    (a : Archive.Ready m bal c) (h : c.frame.L ⊆ J) (t : J ⊆ c.allowed) :
    Archive.Ready m bal {c with allowed := J} := by
  have s : J \ c.frame.S ⊆ c.allowed \ c.frame.S := sdiff_subset_sdiff t Subset.rfl
  have y := a.reachable
  refine ⟨a.active,a.colors,a.valid,
    ⟨y.1,h,fun _ v => y.2.2.1 _ (s v),fun _ v => y.2.2.2 _ (s v)⟩,
    ?_,a.depth,fun _ v => a.kept _ (s v),fun _ v => a.late _ (s v)⟩
  rcases a.recorded with e|⟨V,W,z,P,S,T,x,m,p,t,k⟩
  · exact .inl e
  exact .inr ⟨V,W,z,P,S,T,x,m,p,t,fun _ v => k _ (s v)⟩

end
end FastLDMI.Blocking.Tree
