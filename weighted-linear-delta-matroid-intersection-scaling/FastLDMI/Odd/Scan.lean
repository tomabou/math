import FastLDMI.Odd.Split

/-!
# Charged passes for classifying the requests

Lengths are obtained by scanning the mask cells. The common prefix
and the last small mask are read by one array index or filled with
zeros for an empty sublist.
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

def cardinal (b : Flags d) :=
  addUp (Bound.given d) fun i => ⟨if b i then 1 else (0:ℕ),1+1+1+1⟩

theorem cardinal_eq (b : Flags d) :
    cardinal b = ⟨(mask b).card,loopCost d 4⟩ := by
  simp only [cardinal,addUp_uniform,total_eq,← sum_filter]
  simp [mask]

def counted (P : Problem K d p) :=
  addUp (Bound.given p) fun i =>
    let size := cardinal (P.sets i)
    ⟨if size.value ≤ d/2 then 1 else (0:ℕ),1+1+size.cost+1+1+1+1+1⟩

def countCost (d p : ℕ) := loopCost p (2+loopCost d 4+5)

omit [Field K] in
theorem counted_eq (P : Problem K d p) : counted P = ⟨P.cut.val,countCost d p⟩ := by
  simp only [counted,cardinal_eq,addUp_uniform,total_eq,← sum_filter]
  simp [Problem.cut,countCost,add_assoc]
  rfl

def cutRun (P : Problem K d p) : Result (Fin (p+1)) :=
  let c := counted P
  ⟨⟨c.value,by unfold c; rw [counted_eq]; exact P.cut.isLt⟩,c.cost⟩

omit [Field K] in
theorem cut_eq (P : Problem K d p) : cutRun P = ⟨P.cut,countCost d p⟩ := by
  simp only [cutRun,counted_eq]

def leftMask (P : Problem K d p) (q : Fin (p+1)) :=
  tabulate (Bound.given d) fun i => ⟨P.lastSmall q i,1+1+1+1+1+1+1+1⟩

def rightMask (P : Problem K d p) (q : Fin (p+1)) :=
  tabulate (Bound.given d) fun i => ⟨P.firstLarge q i,1+1+1+1+1+1+1⟩

def residualMask (q : Fin (p+1)) (D : Flags d) := fun i =>
  decide (q.val < p) && !D i

def residualRun (q : Fin (p+1)) (D : Flags d) :=
  tabulate (Bound.given d) fun i =>
    ⟨decide (q.val < p) && !D i,1+1+1+1+1+1+1⟩

theorem residual_eq (q : Fin (p+1)) (D : Flags d) :
    residualRun q D = ⟨residualMask q D,loopCost d 7⟩ := tabulate_uniform _ _ _

def clipRun (A : Sq K d) (D : Flags d) : Result (Sq K d) :=
  let t := tabulate (Bound.given d) fun i => tabulate (Bound.given d) fun j =>
    ⟨if D i && D j then A i j else 0,2+2+1+1+5+1⟩
  ⟨of t.value,t.cost⟩

def rowsCost (p n t : ℕ) := loopCost p (loopCost n t)

theorem clip_eq (A : Sq K d) (D : Flags d) :
    clipRun A D = ⟨clip A (mask D),rowsCost d d 12⟩ := by
  simp only [clipRun,tabulate_uniform]
  congr 1
  ext i j
  simp [clip]

theorem retained {D : Flags d} (i : Fin (p-q.val)) :
    mask (residualMask q D) = (mask D)ᶜ := by
  have h : q.val < p := by have := i.isLt; omega
  ext j; simp [residualMask,h]

theorem leftover (v : P.Valid) (b : RowBasis (clip P.matrix (mask (P.firstLarge P.cut))) D) :
    (mask (residualMask P.cut D)).card ≤ d - d/2 + 1 := by
  by_cases h : P.cut.val < p
  · rw [retained (i:=⟨0,by omega⟩),Finset.card_compl,Fintype.card_fin]
    obtain ⟨x,y⟩ := v.large h
    obtain ⟨_,_,w⟩ := regular_size v.alt b y
    omega
  · simp [residualMask,h,mask]

end
end FastLDMI.Odd
