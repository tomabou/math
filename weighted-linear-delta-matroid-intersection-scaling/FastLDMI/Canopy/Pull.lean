import FastLDMI.Canopy.Congruence

/-! # The pullback includes every old coordinate pair exactly once -/
open Matrix
open scoped Matrix
open Sum Finset LDMI
namespace FastLDMI.Harvest
open Numeric Numeric.Entry Unroll Arbor
variable {T I K W : Type} [DecidableEq T] [DecidableEq I] [DecidableEq W] {k : ℕ}
  [Fintype T] [Fintype I] [Field K] {S : Chart T I K} {U : Finset (Axes T I)}
  {s : Fin k → Event (Axes T I) K} (d : Slot W k) (w : Unroll.Path (plant S) U s)
  {i j : I ⊕ I} {a : Fin k} {t : ℕ}
noncomputable section

def assignment (u : (I ⊕ I) × (I ⊕ I)) : Axes W I × Axes W I :=
  let n := stage w u.1 u.2
  (ptr d s n.val u.1,ptr d s n.val u.2)

theorem assignment_inj : Function.Injective (assignment d w) := by
  rintro ⟨i,j⟩ ⟨x,y⟩ e
  have f := congrArg (owner d s) (congrArg Prod.fst e)
  have g := congrArg (owner d s) (congrArg Prod.snd e)
  simp only [assignment,own,Option.some.injEq] at f g
  rw [f,g]

variable [Fintype W] {w} {B : Matrix (Axes T I) (Axes T I) K}
  (v : Closed w B)
include v

theorem pulled (i j : I ⊕ I) :
    Cone.pull (bill d w B) (lift d w) i j = transformed w 0 (inr i) (inr j) := by
  let f (u : (I ⊕ I) × (I ⊕ I)) :=
    term w (stage w u.1 u.2) i j (inr u.1) (inr u.2)
  let g (u : Axes W I × Axes W I) :=
    lift d w i u.1 * (bill d w B u.1 u.2 * lift d w j u.2)
  have cut : ∀ u ∉ Set.range (assignment d w), g u = 0 := by
    rintro ⟨x,y⟩ u
    have h : bill d w B x y = 0 := by
      by_contra t
      obtain ⟨a,b,n,r,rfl,rfl⟩ := Closed.represented d t
      exact u ⟨(a,b),by simp [assignment,r]⟩
    simp [g,h]
  have eq : ∀ u, f u = g (assignment d w u) := by
    rintro ⟨x,y⟩
    let n := stage w x y
    have l : n.val ≤ k := Nat.le_of_lt_succ n.isLt
    have e : stage w x y = n := rfl
    dsimp only [f,g,assignment,term]
    rw [v.entry d e,lift_at d w v.alt _ l,lift_at d w v.alt _ l]
  have r := Fintype.sum_of_injective _ (assignment_inj d w) f g cut eq
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at r
  rw [← gathered w v.alt]
  simp only [Cone.pull,mv,mul_sum]
  exact r.symm

end
end FastLDMI.Harvest
