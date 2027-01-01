import FastLDMI.Blocking.Pipe.Tree.Descent

/-! Semantic trace of the forecast including all potential winning tickets. -/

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

inductive Agenda (g : Fin N → Fin N) (A B : Sq K N) (k p q : ℕ)
    (S : Finset (Fin N)) : List (Group N K) → ℕ → Physical N K → Forecast N K → Prop
  | stop {ll b z₀} :
      Habitat g A B k p q z₀ S ll b → Agenda g A B k p q S ll b z₀ (.empty ⟨ll,b,z₀⟩)
  | grow {ll X b z₀ rr z₁ f} :
      Descent g A B k p q S ll X b z₀ rr z₁ →
      Agenda g A B k p q S (ll++rr) (b+X.size) z₁ f →
      Agenda g A B k p q S (ll++[X]) b z₀ (f.prepend X b)
  | leaf {ll X b z₀ u v f} :
      Habitat g A B k p q z₀ S (ll++[X]) b → Ends g X u v →
      Agenda g A B k p q S ll (b+2) z₀ f →
      Agenda g A B k p q S (ll++[X]) b z₀ (f.post X ⟨ll,u,v,b⟩)

namespace Agenda
variable (cert : Agenda g A B k p q S ll b z₀ f)
include cert

theorem start : Habitat g A B k p q z₀ S ll b := by
  cases cert with
  | stop a => exact a
  | grow d _ => exact d.start
  | leaf a _ _ => exact a

theorem finish : Habitat g A B k p q f.finish.table S f.finish.path f.finish.date := by
  induction cert with
  | stop a => exact a
  | grow _ _ ih | leaf _ _ _ ih => exact ih

theorem le : b ≤ f.finish.date := by
  induction cert with
  | stop => exact le_rfl
  | grow _ _ ih | leaf _ _ _ ih => exact (Nat.le_add_right ..).trans ih

theorem extend : Extends z₀ f.finish.table b := by
  induction cert with
  | stop => exact .refl ..
  | grow d _ ih => exact d.extend.trans ih (Nat.le_add_right ..)
  | leaf _ _ _ ih => exact (Extends.refl ..).trans ih (Nat.le_add_right ..)

end Agenda

end
end FastLDMI.Blocking.Tree
