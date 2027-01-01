import FastLDMI.Material.Temporary

/-!
# Producing the stream for simultaneous row lifts

The code writes two consecutive groups. No matrix product is
performed during this encoding step.
-/

namespace FastLDMI.Material

open Matrix Finset LDMI Polar Polar.Frontier MM MM.Schur TimeSplit Sweep
open scoped Matrix
noncomputable section

variable {K : Type} [Field K] {n k p m r H N u M : ℕ} {d : Bank} {ε C : ℝ}
variable {A B : Sq K n} {q : Fin k → Fin n} {S : Scheme K k n} {X Y : Rect K k n}

variable {b : Layout m n} {f : Fin k → Fin n} {g : Fin k → Fin m}
  {R : Rect K k m} {L : Sq K m}

def emit (q : Fin k → Fin n) (X : Rect K k n) (tail : List (Event K n)) :
    List (Fin k) → Result (List (Event K n))
  | [] => ⟨tail,1+1⟩
  | i::xs =>
    let z := emit q X tail xs
    let h := tabulate (Bound.given n) fun _ => (⟨false,1⟩ : Result Bool)
    ⟨.fan ⟨q i,X i,h.value,true⟩::z.value,1+1+1+z.cost+1+h.cost+2+2+1+4+1+1⟩

def emitCost (n t : ℕ) := 2+t*(15+loopCost n 1)

omit [Field K] in
theorem emit_eq (q : Fin k → Fin n) (X : Rect K k n) (tail : List (Event K n))
    (xs : List (Fin k)) :
    emit q X tail xs = ⟨pass q X xs ++ tail,emitCost n xs.length⟩ := by
  induction xs with
  | nil => simp [emit,pass,emitCost]
  | cons i xs ih =>
    simp only [emit,tabulate_uniform,ih,List.length_cons]
    congr 1
    unfold emitCost
    ring

def prepare (b : Layout m n) (f : Fin k → Fin n) (g : Fin k → Fin m)
    (R : Rect K k m) (tail : List (Event K n)) :=
  let a := tabulate (Bound.given k) fun i => ⟨b.pos (g i),1+2+2⟩
  let x := tabulate (Bound.given k) fun i => tabulate (Bound.given n) fun j =>
    ⟨if f i = j then (1:K) else 0,2+1+1+1+1⟩
  let y := tabulate (Bound.given k) fun i => tabulate (Bound.given n) fun j =>
    ⟨b.extend (R i) j,1+2+1+1+5+1⟩
  let v := emit f (of y.value) tail (List.finRange k)
  let w := emit a.value (of x.value) v.value (List.finRange k)
  (⟨w.value,1+a.cost+1+x.cost+1+y.cost+2+v.cost+2+w.cost⟩ : Result (List (Event K n)))

def prepareCost (n k : ℕ) := 1+loopCost k 5+1+rowCost k n 6+1+rowCost k n 11+
  2+emitCost n k+2+emitCost n k

theorem prepare_eq (b : Layout m n) (f : Fin k → Fin n) (g : Fin k → Fin m)
    (R : Rect K k m) (tail : List (Event K n)) :
    prepare b f g R tail = ⟨pair b f g R ++ tail,prepareCost n k⟩ := by
  have e : of (fun i j => if f i = j then (1:K) else 0) = units K f := by
    ext i j; simp [units,Star.delta]
  simp only [prepare,tabulate_uniform,e,emit_eq,List.length_finRange,pair,List.append_assoc]
  rfl

theorem prepare_le (n k : ℕ) : prepareCost n k ≤ 128*(n+1)*(k+1) := by
  unfold prepareCost emitCost rowCost loopCost
  nlinarith

def fromSparse (b : Layout m n) (f : Fin k → Fin n) (g : Fin k → Fin m)
    (L : Sq K m) (tail : List (Event K n)) :=
  let y := tabulate (Bound.given k) fun i => tabulate (Bound.given m) fun j =>
    ⟨L (g i) j - (if g i = j then (1:K) else 0),2+5+2+1+1+1+1+1⟩
  let z := prepare b f g (of y.value) tail
  (⟨z.value,1+y.cost+1+z.cost⟩ : Result (List (Event K n)))

theorem fromSparse_spec (w : Slot b f) (g : Fin k → Fin m) (L : Sq K m)
    (tail : List (Event K n)) :
    (fromSparse b f g L tail).value = pair b f g (selectedRows g L) ++ tail ∧
    (fromSparse b f g L tail).cost ≤ 160*(n+1)*(k+1) := by
  have e : of (fun i j => L (g i) j - if g i = j then (1:K) else 0) = selectedRows g L := by
    ext i j; simp [selectedRows,mixing,one_apply]
  simp only [fromSparse,tabulate_uniform,e,prepare_eq]
  refine ⟨trivial,?_⟩
  have y : m ≤ n := by simpa using Fintype.card_le_of_injective b.pos w.layout.injective
  unfold loopCost
  nlinarith [prepare_le n k]

end
end FastLDMI.Material
