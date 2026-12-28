import GMP.Near.Micro.Fusion

/-!
# Handling arbitrary thresholds

All stored keys are bounded by the rank universe. Any query at
or above its upper endpoint returns the length of the sequence.
-/

namespace GMP.Near.Micro

open GMP.Cost GMP.Queries.Digit GMP.Reduction.ArrayCode GMP.Near.Fixed

def Scan.both {X Y Z : Type} {n : X → ℕ} {a : X → Y} {b : X → Z}
    (p : Scan n a) (q : Scan n b) : Scan n (fun x => (a x,b x)) where
  run := Fixed.both p.run q.run
  checked := checkedBoth p.checked q.checked
  value x := by simp only [Fixed.both,Cost.bind,ret,p.value,q.value]
  bound := by
    obtain ⟨A,pa⟩ := p.bound
    obtain ⟨B,qb⟩ := q.bound
    refine ⟨A+B+2,?_⟩
    intro x
    have := pa x
    have := qb x
    simp only [Fixed.both,Cost.bind,ret,Nat.add_mul]
    omega

namespace Pred

variable {X : Type} {v : X → ℕ → ℕ}

def safe (k : ℕ) (v : X → ℕ → ℕ) (z : Pad X) :=
  let limit := (stamp k (z.1.1.1,0,0)).1
  if z.1.2.2.2.2 < limit then access k v z else z.1.2.2.2.1

def safeFormula (k : ℕ) (p : Formula Bit (fun z : X × ℕ => v z.1 z.2)) :
    Formula Bit (safe k v) := by
  let limit := Formula.focus (h := fun z : Pad X => (z.1.1.1,(0 : ℕ),(0 : ℕ)))
    (by certify_cost) ((stampFormula k).left .index)
  exact ((accessFormula k p).pair limit).save (e := fun v : Pad X × ℕ × ℕ =>
    if v.1.1.2.2.2.2 < v.2.2 then v.2.1 else v.1.1.2.2.2.1) (by fixed_formula)

theorem Prepared.safe {s k A a t : ℕ} {c : Catalog} {x : X} {p : Word}
    (ok : Prepared (s*k) A a (v x) p) (data : Valid s A c) :
    Boundary a (v x) t (Pred.safe k v ((c,p.1,p.2,a,t),x)) := by
  simp only [Pred.safe,data.chips.stamp]
  by_cases fit : t < 2^(s*k)
  · rw [ite_eq_left fit]
    exact Prepared.access ok data fit
  rw [ite_eq_right fit]
  exact ⟨le_rfl,fun j hj => iff_of_true hj ((ok.index.fit _ hj).trans_le (le_of_not_gt fit))⟩

end Pred
end GMP.Near.Micro
