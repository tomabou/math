import FastLDMI.Audit.MatrixLoops.Generalized
import FastLDMI.Audit.Field.Compact

/-! # Counter implementation of a compressed principal pivot -/

namespace FastLDMI.Audit.MatrixLoops
open MM MM.Schur

variable {F A B : Type} [Field F] [DecidableEq F] {z : F → Bool} {m : ℕ}

def array (u : Bucket m) : Result (Selection m) :=
  let y := table u.count (fetch u.items) (fun _ => none)
  ⟨⟨u.count.length,fun i => y.value (Fin.cast u.count.correct i)⟩,2+y.cost+2⟩

theorem array_exact (u : Bucket m) : array u = freeze u := by
  simp only [array,table_exact,freeze]

/-- The scan constructs just the selected list, whose entries are then
copied into the index array. Both loops use countdowns. -/
def select (b : Flags m) : Result (Selection m) :=
  let a := FieldCheck.Counter.gatherDown b m le_rfl (FieldCheck.Counter.initial m)
  let r := array a.value
  ⟨r.value,1+4+a.cost+1+r.cost⟩

theorem select_exact (b : Flags m) : select b = compact b := by
  rw [← FieldCheck.Counter.compact_exact]
  simp only [select,array_exact,FieldCheck.Counter.compactBy]

def pipeline (z : F → Bool) (s : Seed) (d : Bank) {A B : Type} :
    Pipeline F A B → A → Result B
  | .basic p,x => operate z s p.code x
  | .solve,x =>
    let y := start z s report x
    ⟨y.value,1+y.cost⟩
  | @Pipeline.product _ _ _ L _ _ _ _ _ _,x =>
    let y := bank d (L+1) x.1 x.2
    ⟨Matrix.of y.value,1+1+1+y.cost⟩
  | .pair u v,x =>
    let y := pipeline z s d u x
    let w := pipeline z s d v x
    ⟨(y.value,w.value),y.cost+w.cost+2⟩
  | .pipe u v,x =>
    let y := pipeline z s d u x
    let w := pipeline z s d v y.value
    ⟨w.value,y.cost+w.cost+1⟩

theorem pipeline_exact (z : F → Bool) (s : Seed) (d : Bank) (p : Pipeline F A B) (x : A) :
    pipeline z s d p x = FieldCheck.steps z s d p x := by
  induction p with
  | basic p => exact operate_exact z s p.code x
  | solve => simp only [pipeline,start_eq,FieldCheck.steps]
  | product => simp only [pipeline,bank_exact,FieldCheck.steps]
  | pair u v hu hv => simp only [pipeline,hu,hv,FieldCheck.steps]
  | pipe u v hu hv => simp only [pipeline,hu,hv,FieldCheck.steps]

def pivot (z : F → Bool) (s : Seed) (d : Bank) (b : Flags m) (x : Sq F m) :
    Result (Bool × Sq F m) :=
  let a := select b
  have h : a.value.size ≤ m := by
    dsimp only [a]
    rw [select_exact]
    exact (compact_chosen b).le
  let y := pipeline z s d (selected h) (x,a.value.index)
  ⟨y.value,a.cost+1+2+2+1+y.cost⟩

private theorem selected_eq (z : F → Bool) (s : Seed) (d : Bank) (x : Sq F m)
    {a b : Result (Selection m)} (h : a.value.size ≤ m) (g : b.value.size ≤ m)
    (e : a = b) :
    pipeline z s d (selected h) (x,a.value.index) =
      FieldCheck.steps z s d (selected g) (x,b.value.index) := by
  cases e
  exact pipeline_exact z s d _ _

theorem compressed_exact (test : ∀ a, z a = true ↔ a = 0)
    (s : Seed) (d : Bank) (b : Flags m) (x : Sq F m) :
    pivot z s d b x = compressed s d b x := by
  rw [← FieldCheck.compressed_exact test]
  have h : (select b).value.size ≤ m := by
    rw [select_exact]
    exact (compact_chosen b).le
  have e := selected_eq z s d x h (compact_chosen b).le (select_exact b)
  simp only [pivot,e,select_exact,FieldCheck.pivot]

theorem compressed_task (test : ∀ a, z a = true ↔ a = 0)
    (s : Seed) (d : Bank) (b : Flags m) (x : Sq F m)
    (v : Bool × Sq F m) (t : ℕ) :
    compressedTask s d (x,b) v t ↔ pivot z s d b x = ⟨v,t⟩ := by
  rw [compressed_exact test]
  rfl

end FastLDMI.Audit.MatrixLoops
