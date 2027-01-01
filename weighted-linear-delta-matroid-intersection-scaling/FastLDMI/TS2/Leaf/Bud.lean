import FastLDMI.TS2.Leaf.Plan

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
namespace Leaf

open Physical
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {P : Input V K} {L M J : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C D U F : V → Prop} {h i j : V} {φ : V → K} {l : ℤ} {mode : Bool}
    {a n m r : ℕ} {d : Fin a → V} {e : Fin n → V} {γ : V → Fin a}
    {X Y : Info V K} {z y z₀ : State a K}

open Atlas
open Pulse (ref read put tab roll bind_val bind_time ref_val ref_time tab_val tab_le roll_le roll_val
  test test_val test_time)
variable [DecidableEq K]

variable {ρ : Fin n → Fin a} {k : Fin n}

def data (K : Type) [Field K] (k i j : Fin n) : Write.Value K :=
  ((1 : Clock.Surface n K) i j,decide (i ≠ k))

def height (k i : Fin n) : ℕ := if i = k then 0 else 1

abbrev Filled (z y : State a K) (ρ : Fin n → Fin a) (k : Fin n) :=
  Write.Filled z y ρ (data K k) (height k)

variable (t : Place C d e ρ k h) (b : Atlas.Grid D d γ) (p : Pending d C z) (g : Filled z y ρ k)
include t b p g

theorem contained : Contained C (snap d γ y) := by
  apply b.contained
  · intro i j u v
    have n : ∀ k, ρ k ≠ j := by
      intro k eq
      apply v
      rw [←eq,t.table]
      exact t.span.mem _
    have x := g.cell i j (Or.inr n)
    have y := (congrArg Prod.fst x).trans (p.1 i u j)
    refine ⟨(congrArg Prod.snd x).trans (p.2 i u j),y.trans ?_⟩
    exact Matrix.one_apply_ne (fun h => v (h ▸ u))
  intro i a
  obtain ⟨j,rfl⟩ := t.span.fill i a
  rw [←t.table]
  exact b.span.mem _

theorem bud (q : V → ℤ) (L : Matrix V V K) : Glue.Bud C h q L (snap d γ y) := by
  refine ⟨contained t b p g,?_,?_,?_⟩
  · intro i u
    obtain ⟨i,rfl⟩ := t.span.fill i u
    rw [←t.table,←(b.model y).age,g.age_on,t.table,←t.root]
    simp only [height,t.span.inj.eq_iff]
  · intro i j u v
    obtain ⟨i,rfl⟩ := t.span.fill i u
    obtain ⟨j,rfl⟩ := t.span.fill j v
    have w : y.pick (ρ i) (ρ j) = decide (i ≠ k) := congrArg Prod.snd (g.cell_on i j)
    rw [←t.table,←t.table,←(b.model y).mem,w,decide_eq_true_eq,t.table,←t.root]
    exact t.span.inj.ne_iff.symm
  intro i j u v
  obtain ⟨i,rfl⟩ := t.span.fill i u
  obtain ⟨j,rfl⟩ := t.span.fill j v
  have w : y.grade (ρ i) (ρ j) = (1 : Clock.Surface n K) i j := congrArg Prod.fst (g.cell_on i j)
  rw [(b.model y).rows,submatrix_apply,t.table,t.table] at w
  rw [w]
  simp [Matrix.one_apply,t.span.inj.eq_iff]

end Leaf

end
end FastLDMI.TS2
