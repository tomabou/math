import FastLDMI.Audit.MatrixLoops.Startup
import FastLDMI.TimeSplit.Tile

/-! # A conversion for every panel of a tall product -/

namespace FastLDMI.Audit.MatrixLoops
open MM MM.Schur

variable {F A : Type} [Field F] {m n p b : ℕ}

namespace Panels
open TimeSplit

def cutRows (b : ℕ) (X : Rect F n m) (k : ℕ) :=
  table (Bound.given b) (fun i =>
    let first := b*k+i.val
    let y := table (Bound.given m) (fun j =>
      ⟨takeRow X first j,1+1+1+1+1+1+1⟩) (fun _ => none)
    ⟨y.value,1+1+1+1+1+y.cost⟩) (fun _ => none)

def block (d : Bank) (b : ℕ) (X : Rect F n m) (Y : Rect F m p) (k : ℕ) :=
  let u := cutRows b X k
  let y := bank d b u.value Y
  Result.mk y.value (1+1+1+u.cost+1+y.cost)

def all (d : Bank) (b : ℕ) (X : Rect F n m) (Y : Rect F m p) :=
  table (Bound.given (blocks n b)) (fun k => block d b X Y k.val) (fun _ => none)

def link (hb : 0 < b) (pages : Fin (blocks n b) → Mat F b p) : Result (Mat F n p) :=
  table (Bound.given n) (fun i =>
    ⟨pages (quotient b i) (residue hb i),1+1+1+1+1+1⟩) (fun _ => none)

/-- Split the left input into row blocks. Even a final entirely padded block is
computed. Only a handle to each required row is copied at the end. -/
def run (d : Bank) (X : Rect F n m) (Y : Rect F m p) :=
  let b := TimeSplit.width m p
  let z := all d b X Y
  let a := link (n := n) (width_pos m p) z.value
  Result.mk a.value (1+1+1+1+1+1+1+1+z.cost+1+a.cost)

theorem block_exact (d : Bank) (b : ℕ) (X : Rect F n m) (Y : Rect F m p) (k : ℕ) :
    block d b X Y k = TimeSplit.one d b X Y k := by
  simp only [block,cutRows,table_exact,bank_exact,TimeSplit.one,TimeSplit.cut]

theorem run_exact (d : Bank) (X : Rect F n m) (Y : Rect F m p) :
    run d X Y = TimeSplit.run d X Y := by
  simp only [run,all,link,block_exact,table_exact,TimeSplit.run,panels,connect]

private theorem visits_lower (f : Fin n → Result A) {u : ℕ} (q : ∀ i, u ≤ (f i).cost)
    (l : List (Fin n)) : l.length * u ≤ visits (fun i => (f i).cost) l := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.length_cons,Nat.succ_mul,visits]
    have := q i
    omega

theorem tabulate_lower (f : Fin n → Result A) {u : ℕ} (q : ∀ i, u ≤ (f i).cost) :
    n * u ≤ (tabulate (Bound.given n) f).cost := by
  have h := visits_lower f q (List.finRange n)
  rw [List.length_finRange] at h
  simp only [tabulate,vec_get]
  omega

/-- The bank comparison, dispatch and coefficient conversion are paid
separately for every block. This needs no restriction on the aspect ratio. -/
theorem run_paid (d : Bank) (X : Rect F n m) (Y : Rect F m p) :
    let b := TimeSplit.width m p
    let i := Bank.choose d.steps b m
    blocks n b * (i.cost+3+Coefficients.fee (d.seeds i.value).tables) ≤
      (TimeSplit.run d X Y).cost := by
  let b := TimeSplit.width m p
  let i := Bank.choose d.steps b m
  let u := i.cost+3+Coefficients.fee (d.seeds i.value).tables
  have h (k : Fin (blocks n b)) : u ≤ (TimeSplit.one d b X Y k.val).cost := by
    have v : u < (d.run b (TimeSplit.cut b X k.val).value Y).cost :=
      bank_paid d b (TimeSplit.cut b X k.val).value Y
    simp only [TimeSplit.one]
    omega
  have q : blocks n b * u ≤ (panels d b X Y).cost :=
    tabulate_lower (fun k : Fin (blocks n b) => TimeSplit.one d b X Y k.val) h
  refine q.trans ?_
  simp only [TimeSplit.run,b]
  omega

end Panels
end FastLDMI.Audit.MatrixLoops
