import FastLDMI.Audit.BlockFrame.Primitive

/-! The absent pair uses two bits. Their digit difference gives the oriented unit corner. Two zero bits give the absent rectangular entry. Neither case reads the dense table. -/

namespace FastLDMI.Audit.BlockFrame
open LDMI DTree Arbor Tier
open scoped Matrix
noncomputable section

variable {T I U V W K A : Type}

inductive Request (T I : Type) where
  | dense (row col : Key T I)
  | digits (i j : Bool)

def Request.address : Request T I → Option (Axes T I × Axes T I)
  | .dense x y => some (x.value,y.value)
  | .digits .. => none

/-- The flag passes through a tagged argument slot in the literal case. -/
def flag (b : Bool) : Run V K Bool :=
  ⟨b,[.load,.load,.jump,.tag,.load,.store]⟩

variable [Field K]

/-- Forward the cache and both decoded addresses to the read routine.
Addressing a row and a cell each take an index and a fetch. -/
def fetch (B : Matrix V V K) (i j : V) : Run V K K :=
  let r := B i
  let a := r j
  ⟨0-a,[.literal,.load,.load,.load,.jump,.load,.load,.index,.jump,
    .row i,.load,.index,.get i j,.sub 0 a,.store]⟩

/-- Share the two literals, branch on the two bits, then pass the
selected registers to the same subtraction and result slot. -/
def difference (i j : Bool) : Run V K K :=
  let x : K := if i then 1 else 0
  let y : K := if j then 1 else 0
  ⟨y-x,[.literal,.literal,.load,.tag,.branch,.load,.load,.tag,.branch,
    .load,.load,.load,.load,.sub y x,.store]⟩

def cell (B : Matrix (Axes T I) (Axes T I) K) (p : Request T I) : Run (Axes T I) K K :=
  match p with
  | .dense i j =>
    let x := i.resolve (K:=K)
    let y := j.resolve (K:=K)
    let z := fetch B x.value y.value
    ⟨z.value,[.tag,.branch,.load] ++ x.trace ++ y.trace ++ z.trace⟩
  | .digits i j =>
    let x := flag (V:=Axes T I) (K:=K) i
    let y := flag (V:=Axes T I) (K:=K) j
    let z := difference (V:=Axes T I) (K:=K) x.value y.value
    ⟨z.value,[.tag,.branch,.load] ++ x.trace ++ y.trace ++ z.trace⟩

def labels : List Arms.Dag.Scalar := [
  .read,.jump,.read,.read,.read,.jump,.read,.read,.write,.read,
  .read,.jump,.read,.read,.write,.read,.read,.read,.read,.jump,
  .read,.read,.read,.jump,.read,.read,.read,.read,.add,.write]

theorem cell_labels (B : Matrix (Axes T I) (Axes T I) K) (p : Request T I) :
    (cell B p).trace.map Step.label = labels := by
  cases p with
  | dense i j => cases i <;> cases j <;> rfl
  | digits => rfl

theorem cell_cost (B : Matrix (Axes T I) (Axes T I) K) (p : Request T I) :
    (cell B p).trace.length = Root.cellFee := by
  rw [← List.length_map (f:=Step.label),cell_labels]
  rfl

theorem cell_accesses (B : Matrix (Axes T I) (Axes T I) K) (p : Request T I) :
    (cell B p).accesses = p.address.toList := by
  cases p with
  | dense i j => cases i <;> cases j <;> rfl
  | digits => rfl

theorem dense_result (B : Matrix (Axes T I) (Axes T I) K) (i j : Key T I) :
    (cell B (.dense i j)).result = ⟨-B i.value j.value,Root.cellFee⟩ := by
  unfold Run.result
  rw [cell_cost]
  simp only [cell,fetch,Key.resolve_value,zero_sub]

theorem digit_result (B : Matrix (Axes T I) (Axes T I) K) (i j : Bool) :
    (cell B (.digits i j)).result =
      ⟨(if j then 1 else 0) - (if i then 1 else 0),Root.cellFee⟩ := rfl

end
end FastLDMI.Audit.BlockFrame
