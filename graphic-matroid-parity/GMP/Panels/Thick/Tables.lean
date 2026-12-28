import GMP.Near.Geo.Edit
import GMP.Panels.Thick.Prefix

/-!
# Executable operations and cost bounds for sparse prefix tables
-/

namespace GMP.Near.Micro.Code

open GMP.Cost GMP.Near.Micro GMP.Near.Fixed GMP.Queries.Digit
open GMP.Reduction.ArrayCode Finset

variable {U X Y Z : Type} {w : X → ℕ} {f : X → Y}

/-!
# Reindexing a charged operation without duplicating its arrays
-/

def refocus {u : U → ℕ} (p : Code w f) {front : U → Z × X} {rear : Z × X → U}
    (pre : Move Bit front) (post : Move Bit rear) (round : ∀ a, rear (front a) = a)
    (le : ∀ a, w (front a).2 ≤ u a) : Code u (fun a => f (front a).2) where
  run a := p.run (front a).2
  checked := by
    have h := Checked.output (.input pre (.frame p.checked)) (.comp .unassoc (.split post .arg))
    simpa only [frame,GMP.Reduction.ArrayCode.keep,Prod.mk.eta,round] using h
  value _ := p.value _
  time := p.time.change _ le

def reassoc {w : X × Y → ℕ} {g : X × Y → Z} (p : Code w g) (U : Type) :
    Code (fun z : X × Y × U => w (z.1,z.2.1)) (fun z => g (z.1,z.2.1)) :=
  p.refocus (front := fun z => (z.2.2,z.1,z.2.1)) (rear := fun z => (z.2.1,z.2.2,z.1))
    (by certify_cost) (by certify_cost) (fun _ => rfl) (fun _ => le_rfl)

def total {n : X → ℕ} {g : X × ℕ → ℕ} (length : Code w n) (price : Poly w n)
    (values : Code (fun z : X × ℕ => w z.1) g) :
    Code w (fun x => ∑ i ∈ range (n x), g (x,i)) := by
  let acc : Code (fun z : X × ℕ × ℕ => w z.1) (fun z => z.2.2) :=
    .fixed _ (by fixed_formula)
  refine (length.loop price (.number w 0) (acc.add (values.reassoc ℕ))).cast ?_
  intro x
  dsimp only
  induction n x with
  | zero => simp [sweep]
  | succ i ih => rw [sweep,ih,sum_range_succ]

def atField {s : X → Sparse} {q : X → ℕ} (p : Code w q) (view : View Bit s) :
    Code w (fun x => (s x).value (q x)) :=
  p.after (Formula.focus (h := fun z : X × ℕ => (s z.1,z.2))
    (.pair (.comp (.fst .arg) view) (.snd .arg)) Geo.readFormula)

def powerOfTwo {i d : X → ℕ} (p : Code w i) (h : Code w d) (a : Poly w d) :
    Code w (fun x => 2^(i x % (d x+1))) :=
  (Code.number w 2).pow (p.mod (h.add (.number w 1))) (a.mono fun _ =>
    Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _)))
end GMP.Near.Micro.Code

namespace GMP.Panels.Thick.Grid

open GMP.Near GMP.Cost GMP.Near.Micro GMP.Near.Fixed GMP.Near.Geo GMP.Queries.Digit
open GMP.Reduction.ArrayCode Finset

variable {X Y Z : Type} {i j h n m b k w x y : ℕ} {s : Sparse}


/-!
# Charging reads and writes of a dyadic grid

Out-of-range loop counters are reduced before exponentiation. For
the counters encountered by the program the reduction is the identity.
-/

abbrev Key := (ℕ × ℕ) × ℕ × ℕ × ℕ

def keyH (v : Key) := v.1.1

def locate (b : Bool) (x : Key × ℕ × ℕ × ℕ × ℕ) : ℕ :=
  let c := x.1
  let i := x.2.1
  let j := x.2.2.1
  let a := c.2.2.1/x.2.2.2.1
  let d := c.2.2.2/x.2.2.2.2
  address c.1.1 c.1.2 (c.2.1,i,if b then a-1 else a,j,if b then d-1 else d)

def locateFormula (b : Bool) : Formula Bit (locate b) := by
  cases b <;> unfold locate address mix <;> fixed_formula

def gated (x : Key × ℕ × ℕ × ℕ × ℕ) :=
  if x.1.2.2.1/x.2.2.2.1%2 = 1 then decide (x.1.2.2.2/x.2.2.2.2%2 = 1) else false

def gateFormula : Formula Bit gated := by unfold gated; fixed_formula

def request (p : Key) (i j : ℕ) :=
  (p,i,j,2^(i%(p.1.1+1)),2^(j%(p.1.1+1)))

def reduce (v : Bool × ℕ) := if v.1 then v.2 else 0

def readAt (x : Key) (i j : ℕ) (s : Sparse) :=
  reduce (gated (request x i j),s.value (locate true (request x i j)))

theorem read_eq (h n k x y : ℕ) (s : Sparse) (a : i ≤ h) (b : j ≤ h) :
    readAt ((h,n),k,x,y) i j s = fetch h n k x y i j s := by
  simp only [readAt,reduce,gated,request,locate,fetch,before,Used,
    Nat.mod_eq_of_lt (Nat.lt_succ_of_le a),Nat.mod_eq_of_lt (Nat.lt_succ_of_le b),
    ite_true]
  by_cases eq : x / 2 ^ i % 2 = 1 <;> simp [eq]

section
variable {w : X → ℕ} {p : X → Key} {a b : X → ℕ} {data : X → Sparse}

def requestCode (z : Code w p) (c : Poly w (fun x => keyH (p x))) (i : Code w a) (j : Code w b) :
    Code w (fun x => request (p x) (a x) (b x)) := by
  let height := z.map (g := keyH) (by unfold keyH; fixed_formula)
  exact z.both (i.both (j.both ((i.powerOfTwo height c).both (j.powerOfTwo height c))))

def readCode (d : View Bit data) (z : Code w p) (c : Poly w (fun x => keyH (p x)))
    (i : Code w a) (j : Code w b) : Code w (fun x => readAt (p x) (a x) (b x) (data x)) := by
  let base := requestCode z c i j
  exact ((base.map gateFormula).both ((base.map (locateFormula true)).atField d)).map
    (g := reduce) (by unfold reduce; fixed_formula)

def read (a : Key) (s : Sparse) := query a.1.1 a.1.2 a.2.1 a.2.2.1 a.2.2.2 s

def lookup (d : View Bit data) (z : Code w p) (c : Poly w (fun x => keyH (p x))) :
    Code w (fun x => read (p x) (data x)) := by
  let count := (z.map (g := keyH) (by unfold keyH; fixed_formula)).add (.number w 1)
  let step : Code (fun u : (X × ℕ) × ℕ => w u.1.1)
      (fun u => readAt (p u.1.1) u.1.2 u.2 (data u.1.1)) :=
    readCode (.comp (.fst (.fst .arg)) d) ((z.left ℕ).left ℕ)
      (c.change (fun u : (X × ℕ) × ℕ => u.1.1) (fun _ => le_rfl))
      (.fixed _ (by fixed_formula)) (.fixed _ (by fixed_formula))
  refine (count.total (c.plus 1) ((count.left ℕ).total
    ((c.plus 1).change Prod.fst (fun _ => le_rfl)) step)).cast ?_
  intro x
  exact sum_congr rfl (fun i hi => sum_congr rfl (fun j hj => read_eq _ _ _ _ _ _
    (Nat.le_of_lt_succ (mem_range.mp hi)) (Nat.le_of_lt_succ (mem_range.mp hj))))

end
end GMP.Panels.Thick.Grid

namespace GMP.Panels.Thick.Grid

open GMP.Near GMP.Cost GMP.Near.Micro GMP.Near.Fixed GMP.Near.Geo GMP.Queries.Digit
open GMP.Reduction.ArrayCode Finset

variable {X Y Z : Type} {i j h n m b k w x y : ℕ} {s : Sparse}


theorem swept {f g : ℕ → X → X} (s : X) (n : ℕ)
    (eq : ∀ i < n, ∀ x, f i x = g i x) :
    Micro.sweep f s n = Micro.sweep g s n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Micro.sweep,Micro.sweep,ih (fun i hi => eq i (by omega)),eq n (by omega)]

def write (a : Key) (s : Sparse) := insert a.1.1 a.1.2 a.2.1 a.2.2.1 a.2.2.2 s

variable {w : X → ℕ} {p : X → Key} {v : X → ℕ}

def increment (z : Code w v) : Edit w (fun x => bump x.2 (v x.1)) := by
  let a := z.left Sparse
  exact .write (a.both ((a.atField (.snd .arg)).add (.number _ 1)))

def update (z : Code w p) (c : Poly w (fun x => keyH (p x))) :
    Edit w (fun x => write (p x.1) x.2) := by
  let count := (z.map (g := keyH) (by unfold keyH; fixed_formula)).add (.number w 1)
  let step : Code (fun u : (X × ℕ) × ℕ => w u.1.1)
      (fun u => locate false (request (p u.1.1) u.1.2 u.2)) :=
    (requestCode ((z.left ℕ).left ℕ) (c.change (fun u : (X × ℕ) × ℕ => u.1.1) (fun _ => le_rfl))
      (.fixed _ (by fixed_formula)) (.fixed _ (by fixed_formula))).map (locateFormula false)
  refine (Edit.loop count (c.plus 1) (Edit.loop (count.left ℕ)
    ((c.plus 1).change Prod.fst (fun _ => le_rfl)) (increment step))).cast ?_
  intro x
  unfold write insert push stripe
  apply swept
  intro i hi u
  apply swept
  intro j hj v
  simp only [keyH] at hi hj
  simp only [locate,request,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj,Bool.false_eq_true,ite_false]
  rfl
end GMP.Panels.Thick.Grid
