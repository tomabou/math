import FastLDMI.Odd.Branch

/-!
# Terminating divide and conquer for simultaneous odd kernels

Each split tests that both child dimensions decrease. A fallback
keeps the code total on arbitrary data. For valid inputs the fallback
at an internal node is unreachable.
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

variable [DecidableEq K]

def direct (s : Seed) (P : Problem K d p) :=
  tabulate (Bound.given p) fun i =>
    let z := leaf s P.matrix (P.sets i) (P.rows i)
    ⟨z.value,1+3+3+1+z.cost⟩

def directCost (s : Seed) (K : Type) [Field K] (d p : ℕ) :=
  loopCost p (8+leafCost s K d)

theorem direct_spec (g : Good s) (v : P.Valid) :
    P.Correct (direct s P).value ∧ (direct s P).cost ≤ directCost s K d p := by
  have e := tabulate_spec (Bound.given p)
    (fun i =>
      let z := leaf s P.matrix (P.sets i) (P.rows i)
      (⟨z.value,1+3+3+1+z.cost⟩ : Result (Answer K d)))
    (T:=8+leafCost s K d) (fun i => Nat.add_le_add_left (leaf_cost g _ _ _) _)
  unfold direct
  rw [e.1]
  exact ⟨fun i => leaf_ok g (v.lines i),e.2⟩

def checkCost := 1+1+1+1

def progressCost := 2+2+1+1+1+1

def solve (s : Seed) (bank : Bank) {d p : ℕ} (P : Problem K d p) :
    Result (Solutions K d p) :=
  if d ≤ 8 then
    let z := direct s P
    ⟨z.value,checkCost+z.cost⟩
  else
    let a := prepare s P
    let b := a.value
    if h : b.left.size < d ∧ b.right.size < d then
      let l := b.runFirst P
      let r := b.runSecond bank P
      let x := solve s bank l.value
      let y := solve s bank r.value
      let z := b.runJoin bank P x.value y.value
      ⟨z.value,checkCost+a.cost+progressCost+1+l.cost+1+r.cost+1+1+1+z.cost+x.cost+y.cost⟩
    else
      let z := direct s P
      ⟨z.value,checkCost+a.cost+progressCost+1+z.cost⟩
termination_by d
decreasing_by exact h.1
              exact h.2

theorem solve_direct (s : Seed) (bank : Bank) (P : Problem K d p) (h : d ≤ 8) :
    solve s bank P = ⟨(direct s P).value,checkCost+(direct s P).cost⟩ := by
  rw [solve,if_pos h]

def overhead (s : Seed) (bank : Bank) (P : Problem K d p) :=
  let a := prepare s P
  let b := a.value
  checkCost+a.cost+progressCost+1+b.firstCost+1+b.secondCost bank+1+1+1+b.joinCost bank

theorem solve_split (g : Good s) (t : bank.Good) (v : P.Valid) (h : 8 < d) :
    let b := (prepare s P).value
    let x := solve s bank (b.first P)
    let y := solve s bank (b.second P)
    solve s bank P = ⟨b.join P x.value y.value,overhead s bank P+x.cost+y.cost⟩ := by
  rw [solve.eq_1 s bank P,if_neg h.not_ge]
  simp only [dif_pos ((prepare_ok g v).progress v h),Partition.runFirst_eq,
    Partition.runSecond_eq _ _ _ t,Partition.runJoin_eq _ _ _ t,overhead]

end
end FastLDMI.Odd
