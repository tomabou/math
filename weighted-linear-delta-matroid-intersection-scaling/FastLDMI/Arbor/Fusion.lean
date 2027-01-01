import FastLDMI.Rebuild.Run
import FastLDMI.Motion.Plan

/-!
# Retouching a positive branch

The row update takes place at the current prices. It is also permitted
at the bottom of the branch. The two rows can be stored as one row at
the original hub. No unary vertices are needed in the price forest.
-/
open Matrix Finset Sum LDMI
open scoped Matrix symmDiff
namespace FastLDMI.Polar
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {q : V → ℤ} {h : V} {f g : V → K} {l k : ℤ} {B : Matrix V V K}

@[simp] theorem turn_empty (K : Type) [Field K] : turn K (∅ : Finset V) = 1 := by
  ext i j
  change (1 : Change V K) (Polar.changeAt ∅ i) j = (1 : Change V K) i j
  suffices e : Polar.changeAt ∅ i = i by rw [e]
  rcases i with i|i <;> simp [Polar.changeAt]

omit [Fintype V] in
theorem grow_add (q : V → ℤ) (h : V) (l k : ℤ) :
    grow (grow q h l) h k = grow q h (l+k) := by
  ext i
  simp only [grow]; split <;> omega

omit [Fintype V] in
theorem Ready.down (p : Ready (grow q h l) h g) (w : 0 ≤ l) : Ready q h g := by
  refine ⟨p.unit,fun i n => ?_⟩
  have b := p.downward _ n
  simp only [grow,if_pos rfl] at b
  split at b <;> first | omega | grind

def combine (h : V) (f g : V → K) : V → K := g - Star.unitVec K h + f

omit [Fintype V] in
theorem Ready.combine (p : Ready q h f) (r : Ready q h g) : Ready q h (combine h f g) := by
  refine ⟨by simp [Polar.combine,p.unit,r.unit],fun i n => ?_⟩
  by_cases d : h = i
  · rw [d]
  by_cases e : f i = 0
  · exact r.downward _ (fun v => n (by simp [Polar.combine,e,v,Star.delta,d]))
  exact p.downward _ e

theorem fan_compose (p : g h = 1) (f : V → K) :
    fan h g * fan h f = fan h (combine h f g) := by
  apply Matrix.ext_of_mulVec_single
  intro i
  let x : V → K := Pi.single i (1:K)
  change _ *ᵥ x = _ *ᵥ x
  rw [← mulVec_mulVec]
  ext j
  rw [fan_mv,fan_mv h (combine h f g)]
  by_cases e : j = h
  · rw [if_pos e,if_pos e,combine,add_dotProduct,← fan_dot
      (show (g - Star.unitVec K h) h = 0 by simp [p]) f x,
      sub_dotProduct,Star.unit_dot,fan_mv,if_pos rfl,sub_add_cancel]
  rw [if_neg e,if_neg e,fan_mv,if_neg e]

theorem fuse_compose (p : g h = 1) (f : V → K) (B : Matrix V V K) :
    basis (fan h g) * fuse h f B = fuse h (combine h f g) B := by
  rw [fuse,fuse,← Matrix.mul_assoc,basis_mul,fan_compose p]

namespace Table
variable {S : Table V K} {A : Change V K}

theorem Relation.left (S : Table V K) (A : Change V K) : Relation (S.act A) S ∅ A := by
  have y (J : Finset V) : J ∆ ∅ = J := by ext; simp [mem_symmDiff]
  constructor
  · intro J; rw [y]; rfl
  · intro J _; rw [y]; rfl
  simp [Table.act]

theorem Good.refresh (b : S.Ordinary) (w : 0 < l) (u : (S.rise h l).Good h)
    (p : Ready (grow S.q h l) h g) (r : 0 < k) :
    (S.act (basis (fan h g))).Ordinary ∧ ((S.act (basis (fan h g))).rise h k).Good h := by
  have v := Relation.left S (basis (fan h g))
  have z : Along S.q h S.q h l (basis (fan h g)) :=
    ⟨(p.down w.le).compatible.preserves,p.compatible.preserves⟩
  have t := v.ordinary z w b
  exact ⟨t,(v.good z w b u).length t w r⟩

theorem refresh_branch (b : (S.act (fuse h f B)).Ordinary) (w : 0 < l)
    (u : ((S.act (fuse h f B)).rise h l).Good h) (a : Ready S.q h f)
    (p : Ready (grow S.q h l) h g) (r : 0 < k) :
    let T := S.act (fuse h (combine h f g) B)
    Ready S.q h (combine h f g) ∧ T.Ordinary ∧ (T.rise h k).Good h := by
  refine ⟨a.combine (p.down w.le),?_⟩
  have v := u.refresh b w p r
  have e : (S.act (fuse h f B)).act (basis (fan h g)) = S.act (fuse h (combine h f g) B) := by
    simp only [Table.act,← Matrix.mul_assoc,fuse_compose p.unit]
  rw [e] at v
  exact v

end Table
end
end FastLDMI.Polar
