import FastLDMI.Tier.RestorePrice.Assign

/-! # Slack bounds for all first-stage contact tests -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.RestorePrice
open Polar Bundle Arbor Motion Port Sectional Gliding.Weak Weak WeakPrice
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
    [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
    {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
    {X A B : Matrix V V K} {x y : Store V K} {c d : V → Prop} {h i j : V}
    {q p : V → ℤ} {e : U → V} {C D J : Finset V}
    {m n a b : ℕ}


variable {δ : ℤ} {t r : Finset V} {g : V → V} {alg : Algorithm V K} {κ : ℕ}

variable {R : Matrix V V K}

variable {σ τ : V → V}

variable {F G E : Matrix V V K}

variable {w l : ℤ} {k : V → V}

variable {g₁ g₂ : V → V} {q₁ q₂ : V → ℤ}

variable {X₀ X₁ : Matrix V V K}

variable {u₀ u₁ u₂ : Point V K}

variable {ξ : Base V K} {w₀ w₁ w₂ : Tiny.Work V K}

variable {v : Axis V}

variable {s : ℕ} {α β : Jobs V K} {ρ : Move V}

variable {dΩ : Branch ξ s α β ρ}


def Budgeted (ξ : Base V K) (s : ℕ) := Slack ξ.low.q ξ.cross (2*s)

theorem same_link (u : Zone ξ m δ g w₀ M A) (e : ξ.top.m i = ξ.top.m j) :
    Table.inBasis A ξ.cross i j = w₀.links i j := by
  rw [u.internal,diagonal_in e]

theorem block_need (w : blockRows g τ ρ X i j ≠ 0) :
    ρ.down (τ i) ∧ label g τ ρ i = g j ∧ X (τ i) j ≠ 0 := by
  by_cases u : ρ.down (τ i) ∧ label g τ ρ i = g j
  · exact ⟨u.1,u.2,fun t => w (by rw [blockRows,of_apply,if_pos u,t])⟩
  exact (w (if_neg u)).elim

namespace Branch
variable (z : Branch ξ s α β ρ) (u : Shuttle ξ.mate τ)
include z u

theorem block_rows (X : Matrix V V K) :
    Rows ξ.mate (blockRows β.key τ ρ X) := by
  intro i j n
  obtain ⟨a,b,_⟩ := block_need n
  exact ⟨z.slot u a,(z.sibling₀ u a b).2.2⟩

theorem block_loc (X : Matrix V V K) :
    Aligned (label β.key τ ρ) (blockRows β.key τ ρ X) := by
  intro i j n
  obtain ⟨a,b,_⟩ := block_need n
  exact b.trans (z.unchanged u (z.sibling₀ u a b).2.2).symm

theorem block_test (r : Zone ξ m δ β.key w₀ M A) (c : Paid ξ β w₀ A 0)
    (w : Budgeted ξ s) :
    Test w₀.output ξ.mate (label β.key τ ρ) (quote τ w₀.output.q)
      (blockRows β.key τ ρ w₀.links) (4*s) := by
  refine ⟨z.block_rows u _,z.block_loc u _,?_⟩
  intro i j n
  obtain ⟨a,b,v⟩ := block_need n
  obtain ⟨e,_,d⟩ := z.sibling₀ u a b
  rw [←same_link r (z.upper.last e)] at v
  have y := wp4 s w (z.child.drift _) (z.child.drift _) (c _ (z.real a)) (c _ d) v
  rw [quote,Function.comp_apply,Nat.cast_mul,Nat.cast_ofNat]
  exact y

theorem peer (a : ρ.down (τ i)) (r : ρ.down (τ j))
    (f : label β.key τ ρ i = label β.key τ ρ j) :
    β.key (τ i) = β.key (τ j) := by
  rw [label,if_pos a,label,if_pos r] at f
  exact (z.partition _ _).mpr
    ⟨(z.target a).1.symm.trans ((z.merges f).trans (z.target r).1),a.trans r.symm⟩

end Branch

end
end FastLDMI.Tier.RestorePrice
