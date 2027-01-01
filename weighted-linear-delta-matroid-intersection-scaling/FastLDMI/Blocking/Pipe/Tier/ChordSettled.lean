import FastLDMI.Blocking.Pipe.Tier.ChordCount

/-! # The abstract final relabeling is the identity on grouped masks -/

open Finset LDMI
namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Chord
open Micro Arms.Dag Spool Control
open MM (Result)
noncomputable section

set_option synthInstance.maxSize 2000
variable {I K D : Type} [LinearOrder I] [Field K] [DecidableEq K]
    {T S U V L H : Finset I} {A : I → I → K}
    {i j k : I} {x : I → K} {χ φ ψ : I → I}
    {o : Arms.Dag.Order I} {r : Room o}
    {g : Circuit I} {e : Gate I} {a b n m : ℕ} {l : List ℕ}

variable {t : ℕ → Option I} {p : ℕ → Bool} {u v : Option I} {c : List (I × I)}

open Numeric Numeric.Power
variable {δ : ℕ} {α β : Type} {R : Finset I} {xs : List I}

variable {w : Bins I} {P Q : Finset I} {p₀ : Plan I K} {q₀ : LayoutPlan I K}

open RestorePlan
variable [Fintype I]


theorem repaint_id (c : Canonical T χ) (s : U ⊆ T) (h : SameClass χ U) :
    repaint (cluster T χ U) χ = χ := by
  have q : SameClass χ (cluster T χ U) :=
    (Wire.same_image (Wire.projected Coarse.refl s)).mp h
  funext i
  by_cases j : i ∈ cluster T χ U
  · have v := cluster_sub j
    have m : χ i ∈ cluster T χ U := by
      refine in_cluster.mpr ⟨c.root _ v,?_⟩
      rw [c.fixed _ v]
      exact (in_cluster.mp j).2
    apply le_antisymm
    · rw [repaint_eq j m]
      exact repaint_le m
    have n := repaint_at (φ:=χ) j
    exact (q _ j _ n).le.trans (c.low _ (cluster_sub n))
  exact if_neg j

theorem settled (c : Canonical (L \ S) χ)
    (m : LayoutPlan.Agrees g (L \ S) χ q₀ p₀)
    (f : Pipe.Fits A S L p₀) :
    Pipe.finish (L \ S) p₀ χ = χ := by
  induction m with
  | base => rfl
  | add _ ih =>
    cases f with
    | add _ f => exact ih f
  | put _ _ k _ ih =>
    cases f with
    | put r _ e =>
      simp only [Pipe.finish,ih e,repaint_id c r.sub k]

theorem smaller (c : Coarse T φ χ) (p : Canonical T φ) :
    (T.image χ).card ≤ (T.image φ).card := by
  have v : T.image χ ⊆ (T.image φ).image χ := by
    intro a m
    obtain ⟨i,n,rfl⟩ := mem_image.mp m
    exact mem_image.mpr ⟨φ i,mem_image_of_mem _ n,c _ (p.root i n) i n (p.fixed i n)⟩
  exact (card_le_card v).trans card_image_le

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Chord
