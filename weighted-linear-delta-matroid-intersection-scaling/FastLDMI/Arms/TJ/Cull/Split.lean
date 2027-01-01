import FastLDMI.Arms.TJ.Cull.Leaf

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Cull

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {A L J U R Z : Finset I} {φ ψ ξ : I → I} {C : Board I K}
    {M : I → Symbol I K} {ρ η τ : I → K} {i j k b : I}
    {P Q : Script I K} {S : List (Script I K)} {T : List (I × I)}
    {l r t : List (Label I K)} {o : Order I} {n : ℕ}

variable [DecidableEq K] {X Y : Symbol I K}
  {s t w G H : Finset I} {a c d : I} {m : ℕ} {α : K}
  {l₀ l₁ : Trail I K} {ar : Term I K}

variable {e : Bool} {v : Style K}

def joined (M : I → Symbol I K) (A : Finset I) (φ : I → I) (k : I)
    (P : Script I K) (w : Finset I) (Y : Symbol I K) (Q : Script I K) :=
  Script.fork (firstPart M A φ k P) (.lift w Y Q)

theorem parse_split (u : k ∈ A) (n : ℕ)
    (p : Encoded M A φ P (if (M j).r k = 0 then min (φ k) j else φ k)
      (if (M j).r k = 0 then 1 else n+2) a l₀)
    (q : Encoded M A φ Q a (if (M j).r k = 0 then n else 1) b l₁)
    (m : (if (M j).r k = 0 then decide (φ k < j) else true) = e)
    (y : (if (M j).r k = 0 then Style.pair else .temp (negB Y.e)) = v) :
    Encoded M A φ (joined M A φ k P w Y Q) j n b (.branch v e (φ k) l₀ l₁) := by
  refine ⟨?_,?_,?_⟩
  · unfold joined firstPart
    rw [parse,if_pos u]
    simp only [p.get,q.get,m,y]
  · unfold joined firstPart
    rw [parse,if_pos u]
    simp only [p.get,Script.size]
    have z : branchCost = 40 := rfl
    rw [z]
    have h := p.paid
    have h' := q.paid
    omega
  · have h := p.nodes
    have h' := q.nodes
    simp only [joined,firstPart,Script.size,Trail.nodes]
    omega

structure Partition (i : I) (U R Z : Finset I) : Prop where
  left : i ∉ U
  right : i ∉ R
  disjoint : Disjoint U R
  union : insert i (U ∪ R) ⊆ Z

theorem split_model {X₁ X₂ : Symbol I K} (u : k ∈ A)
    (p : Model M A φ P X₁ d a U l₀) (q : Model M A φ Q X₂ a b R l₁)
    (h : Partition (φ k) U R Z)
    (u₀ : (if (M j).r k = 0 then min (φ k) j else φ k) = d)
    (u₁ : (if (M j).r k = 0 then 1 else X.e.size+2) = X₁.e.size)
    (u₂ : (if (M j).r k = 0 then X.e.size else 1) = X₂.e.size)
    (m : (if (M j).r k = 0 then decide (φ k < j) else true) = e)
    (y : (if (M j).r k = 0 then Style.pair else .temp (negB Y.e)) = v)
    (z : ∀ ρ, X₁.e.val ρ = flip e (ρ (φ k)) (v.give (X.e.val ρ) (ρ j)) ∧
      ρ d = flip e (v.give (X.e.val ρ) (ρ j)) (ρ (φ k)) ∧
      X₂.e.val ρ = v.hold (X.e.val ρ) (ρ j)) :
    Model M A φ (joined M A φ k P w Y Q) X j b Z (.branch v e (φ k) l₀ l₁) := by
  refine ⟨parse_split u X.e.size (a:=a) ?_ ?_ m y,?_,?_,?_⟩
  · rw [u₀,u₁];exact p.parsed
  · rw [u₂];exact q.parsed
  · intro ρ
    obtain ⟨l,f,g⟩ := z ρ
    simp only [Trail.run,←l,←f,←g,p.exact ρ,q.exact ρ,joined,fire,firstPart]
  · exact (insert_subset_insert _ (union_subset_union p.used q.used)).trans h.union
  exact ⟨fun t => h.left (p.used t),fun t => h.right (q.used t),
    Disjoint.mono p.used q.used h.disjoint,p.fresh,q.fresh⟩

end Cull

end
end FastLDMI.Arms.TJ
