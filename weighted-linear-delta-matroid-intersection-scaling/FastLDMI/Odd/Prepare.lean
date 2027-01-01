import FastLDMI.Odd.Partition

/-!
# Charging the partition and the common pivot
-/

namespace FastLDMI.Odd
open Matrix Finset LDMI Polar MM MM.Schur
open scoped Matrix
noncomputable section

variable {K : Type} [Field K] {d p m r n : ℕ}
  {A B : Sq K d} {R J : Finset (Fin d)} {z w f t : Fin d → K}
  {a b c : K} {D : Flags d} {i j k : Fin d}
variable {P : Problem K d p} {q : Fin (p+1)} {s : Seed} {bank : Bank}
   {X : Solutions K d p} {g : Fin m → Fin d}

omit [Field K] in
theorem leftMask_eq (P : Problem K d p) (q : Fin (p+1)) :
    leftMask P q = ⟨P.lastSmall q,loopCost d 8⟩ := tabulate_uniform _ _ _

omit [Field K] in
theorem rightMask_eq (P : Problem K d p) (q : Fin (p+1)) :
    rightMask P q = ⟨P.firstLarge q,loopCost d 7⟩ := tabulate_uniform _ _ _

variable [DecidableEq K]

def prepare (s : Seed) (P : Problem K d p) : Result (Partition K d p) :=
  let c := cutRun P
  let l := leftMask P c.value
  let a := rightMask P c.value
  let m := clipRun P.matrix a.value
  let r := eliminate s m.value
  let D := r.value.2.1.1
  let h := principal s D P.matrix
  let t := residualRun c.value D
  let u := compact l.value
  let w := compact t.value
  ⟨⟨c.value,u.value,D,h.value.2,w.value⟩,1+c.cost+1+l.cost+1+a.cost+2+m.cost+
    1+r.cost+3+2+h.cost+1+t.cost+1+u.cost+1+w.cost+1+5⟩

theorem prepare_ok (g : Good s) (v : P.Valid) : (prepare s P).value.Valid P := by
  let M := clip P.matrix (mask (P.firstLarge P.cut))
  have e := (eliminate_valid g M).rows
  have t := principal_valid g (eliminate s M).value.2.1.1 P.matrix
  have y := t.regular.mpr (regular_prefix v.alt e)
  simp only [prepare,cut_eq,leftMask_eq,rightMask_eq,clip_eq,residual_eq]
  exact ⟨rfl,compact_chosen _,compact_chosen _,e,t.alternating v.alt y,t.swap y⟩

def elimCost (s : Seed) (K : Type) [Field K] (d : ℕ) := budget s K d d (depth d d)

def area (d p : ℕ) := (d+p+1)*(d+1)

theorem prepare_cost (g : Good s) (P : Problem K d p) :
    (prepare s P).cost ≤ 2*elimCost s K d + 256*area d p := by
  let M := clip P.matrix (mask (P.firstLarge P.cut))
  let D := (eliminate s M).value.2.1.1
  have c₁ := compact_cost (P.lastSmall P.cut)
  have c₂ := compact_cost (residualMask P.cut D)
  have c₃ := eliminate_le g M
  have c₄ := principal_le g D P.matrix
  simp only [prepare,cut_eq,leftMask_eq,rightMask_eq,clip_eq,residual_eq,
    countCost,rowsCost,loopCost,area,elimCost]
  unfold D M at c₂ c₄
  unfold M at c₃
  nlinarith

end
end FastLDMI.Odd
