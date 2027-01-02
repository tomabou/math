import NR53.FoldRead
import NR53.FileSetup

/-! A bounded scalar scan of the two membership masks and a pointwise update of the stored row. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Reduce
open Wedge Spin Spin.Fold Replace
variable {F : Type} [Field F] {I : Type*} {n k i o : ℕ}
  {t u : Replace.Packet F} {a b : Slip F (Fin n)} {xs ys : List (Slip F (Fin n))}
open scoped Classical

abbrev Item (F : Type) := Directive × Mem F
variable {x y : Item F}

def fetch (t : Replace.Packet F) (o : ℕ) : Item F := (t.2.1.2 o,t.2.2 o)

def put (n : ℕ) (t : Replace.Packet F) (o : ℕ) (x : Item F) : Replace.Packet F :=
  (o+1,(n,store t.2.1.2 o x.1),store t.2.2 o x.2)

def sameAt (x y h : Bool) : Bool :=
  if x then (if y then h else false) else if y then false else h

def masks (d e : Mem Bool) := scan true (fun i => sameAt (d i) (e i))

def test (n : ℕ) (x y : Item F) : Bool :=
  if decide (x.1.1 = y.1.1) then masks x.1.2.2.2.2 y.1.2.2.2.2 n else false

def overlay (n : ℕ) (x y : Item F) : Item F :=
  ((y.1.1,y.1.2.1,y.1.2.2.1,y.1.2.2.2.1 + x.1.2.2.2.1,y.1.2.2.2.2),
    tab 0 n (fun i => y.2 i + x.2 i - (if decide (y.1.1 = i) then 1 else 0)))

def update (n : ℕ) (x : Item F) (t : Replace.Packet F) :=
  let k := t.1 - 1
  let y := fetch t k
  if decide (0 < t.1) then
    if test n x y then put n t k (overlay n x y) else put n t t.1 x
  else put n t t.1 x

def first (n : ℕ) (t : Replace.Packet F) : Replace.Packet F :=
  (0,(n,t.2.1.2),t.2.2)

/-- Canonical unused cells allow a traversal that combines adjacent records
before writing them. -/
def base (F : Type) [Field F] (n : ℕ) : Replace.Packet F :=
  (0,(n,fun _ => (0,(fun _ => 0),0,0,fun _ => false)),fun _ _ => 0)

def scanTo (n : ℕ) (t : Replace.Packet F) :=
  scan (base F n) (fun k => update n (fetch t k))

def pack (n : ℕ) (t : Replace.Packet F) := scanTo n t t.1

structure Note (n : ℕ) (x : Item F) (a : Slip F (Fin n)) : Prop where
  area : ∀ i : Fin n, x.1.2.2.2.2 i.val ↔ i ∈ a.domain
  time : x.1.2.2.2.1 = a.width
  base : x.1.2.2.1 = a.bottom
  pin : x.1.1 = a.center.val
  row : ∀ i : Fin n, x.2 i.val = a.values i

theorem has_note :
    Has (orderTag n t) o a ↔ o < t.1 ∧ Note n (fetch t o) a := by
  have v (h : o < t.1) (i : Fin n) :
      (orderTag n t).col o i = (fetch t o).2 i.val := by
    change rectangle t.1 n t.2.2 o i.val = t.2.2 o i.val
    rw [rectangle,tab_in _ _ h,tab_in _ _ i.isLt]
  constructor
  · intro m
    exact ⟨m.valid,m.area,m.time,m.base,m.pin,fun i => (v m.valid i).symm.trans (congrFun m.row i)⟩
  · rintro ⟨h,m⟩
    exact ⟨h,m.area,m.time,m.base,m.pin,funext (fun i => (v h i).trans (m.row i))⟩

theorem masks_ok (x y : Mem Bool) (n : ℕ) :
    masks x y n ↔ ∀ i : Fin n, x i.val = y i.val := by
  have a : masks x y n ↔ ∀ i < n, x i = y i := by
    induction n with
    | zero => simp [masks,scan]
    | succ n ih =>
      change sameAt (x n) (y n) (masks x y n) = true ↔ _
      rw [Nat.forall_lt_succ_right,← ih]
      cases x n <;> cases y n <;> simp [sameAt]
  exact a.trans ⟨fun g i => g i.val i.isLt,fun g i h => g ⟨i,h⟩⟩

theorem Note.test_ok (h : Note n x a) (g : Note n y b) : test n x y ↔ Joins a b := by
  have d : masks x.1.2.2.2.2 y.1.2.2.2.2 n ↔ a.domain = b.domain := by
    rw [masks_ok,Set.ext_iff]
    exact forall_congr' fun i => by rw [← h.area,← g.area];simp
  simp [test,h.pin,g.pin,Fin.val_inj,d,Joins]

theorem Note.overlay_ok (h : Note n x a) (g : Note n y b) :
    Note n (overlay n x y) (joined a b) := by
  refine ⟨g.area,congrArg₂ (· + ·) g.time h.time,g.base,g.pin,?_⟩
  intro i
  by_cases z : b.center = i
  · subst i
    simp [overlay,joined,h.row,g.row,g.pin,splice,Skew.axis]
  simp [z,Ne.symm z,overlay,joined,h.row i,g.row i,g.pin,Fin.val_inj,splice,Skew.axis]

end NR53.Branched.Reduce
