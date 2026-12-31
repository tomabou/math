import NR53.FixedLogic
import NR53.Oblique
import NR53.Frame

/-! Computing the P.1.3 projection from required-column entries and
the price array. All equality tests and both inversions are charged. -/
set_option autoImplicit false
namespace NR53.Phase
open Matrix Finset Elim
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X : Type}
  {s : ℝ} {a : I → X} {n t : I → ℕ} {A K B : I → Grid F} {L : I → Mem ℤ}

def faceTable (n : ℕ) (K : Grid F) (L : Mem ℤ) :=
  rectangle n n (fun i j => if L i + L j = 0 then K i j else 0)

def complement (n : ℕ) (A : Grid F) :=
  rectangle n n (fun i j => (if i = j then 1 else 0) - A i j)

def addTable (n : ℕ) (A B : Grid F) :=
  rectangle n n (fun i j => A i j + B i j)

def projection (n : ℕ) (K E B : Grid F) :=
  let M := complement n (mm n E B)
  mm n M (invert n (addTable n M (mm n K B))).2

omit [DecidableEq F] in
theorem face_spec (n : ℕ) (K : Grid F) (t : TreeData) :
    block n n (faceTable n K t.2.1) = (readTree n t).face (block n n K) := by
  rw [faceTable,block_rect]; rfl

omit [DecidableEq F] in
theorem complement_spec (n : ℕ) (A : Grid F) :
    block n n (complement n A) = 1 - block n n A := by
  rw [complement,block_rect]
  ext i j
  simp [block,Matrix.one_apply,Fin.ext_iff]

omit [DecidableEq F] in
theorem add_spec (n : ℕ) (A B : Grid F) :
    block n n (addTable n A B) = block n n A + block n n B := by
  rw [addTable,block_rect]; rfl

theorem projection_spec {m : ℕ} {K B : Grid F} {t : TreeData}
    (loc : (readTree m t).located (block m m K))
    (b : CrossInverse ((readTree m t).face (block m m K)) (block m m B)) :
    block m m (projection m K (faceTable m K t.2.1) B) =
      (readTree m t).project (block m m K) (block m m B) := by
  let E := faceTable m K t.2.1
  let M := complement m (mm m E B)
  let N := addTable m M (mm m K B)
  have eq : block m m N = (readTree m t).lift (block m m K) (block m m B) := by
    simp only [N,M,E,add_spec,complement_spec,block_mm,face_spec,Prices.lift]
    abel
  have v := invert_spec m N
  have ok : (invert m N).1 = true := v.1.mpr (by rw [eq]; exact loc.unit_lift b)
  change block m m (mm m M (invert m N).2) = _
  rw [block_mm,v.2 ok,eq,Prices.project]
  simp only [M,E,complement_spec,block_mm,face_spec]

variable (h : Dense F s n t)
include h

theorem paid_face (size : Paid F a n (bill s n t)) (mat : Paid F a K (bill s n t))
    (prices : Paid F a L (bill s n t)) :
    Paid F a (fun i => faceTable (n i) (K i) (L i)) (bill s n t) := by
  have x := Fixed.var (F := F) (X := ℕ × Grid F × Mem ℤ)
  have z := Fixed.var (F := F) (X := ((ℕ × Grid F × Mem ℤ) × ℕ) × ℕ)
  have y := z.fst.fst.snd
  have test := ((y.snd.get z.fst.snd).plus (y.snd.get z.snd)).sameInt (.int 0)
  have value := Fixed.by_test test ((y.fst.get z.fst.snd).get z.snd) (.lit 0)
  exact (size.pair (mat.pair prices)).seq (x.fst.payRect x.fst value _ h.budget h.square)

theorem paid_complement (size : Paid F a n (bill s n t)) (mat : Paid F a A (bill s n t)) :
    Paid F a (fun i => complement (n i) (A i)) (bill s n t) := by
  have x := Fixed.var (F := F) (X := ℕ × Grid F)
  have z := Fixed.var (F := F) (X := ((ℕ × Grid F) × ℕ) × ℕ)
  have v := Fixed.by_test (z.fst.snd.eq z.snd) (.lit 1) (.lit 0)
  exact (size.pair mat).seq (x.fst.payRect x.fst
    (v.sub ((z.fst.fst.snd.get z.fst.snd).get z.snd)) _ h.budget h.square)

theorem paid_add (size : Paid F a n (bill s n t)) (l : Paid F a A (bill s n t))
    (r : Paid F a B (bill s n t)) :
    Paid F a (fun i => addTable (n i) (A i) (B i)) (bill s n t) := by
  have x := Fixed.var (F := F) (X := ℕ × Grid F × Grid F)
  have z := Fixed.var (F := F) (X := ((ℕ × Grid F × Grid F) × ℕ) × ℕ)
  have y := z.fst.fst.snd
  exact (size.pair (l.pair r)).seq (x.fst.payRect x.fst
    (((y.fst.get z.fst.snd).get z.snd).add ((y.snd.get z.fst.snd).get z.snd))
    _ h.budget h.square)

theorem paid_projection (size : Paid F a n (bill s n t)) (mat : Paid F a K (bill s n t))
    (face : Paid F a A (bill s n t)) (inv : Paid F a B (bill s n t)) :
    Paid F a (fun i => projection (n i) (K i) (A i) (B i)) (bill s n t) := by
  have M := paid_complement h size (h.product size face inv)
  have N := paid_add h size M (h.product size mat inv)
  exact h.product size M (h.invert size N).snd

end NR53.Phase
