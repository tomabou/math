import FastLDMI.Blocking.Buffer

/-! Build the two pending outer products by reading two rows, two
columns, and the chosen two-by-two minor through the pending buffer. -/

namespace FastLDMI.Blocking.Root.Buffer
open MM Term

abbrev Call (K : Type) (m n k : ℕ) :=
  Buffer K m n k × (Fin m × Fin m) × Fin n × Fin n

variable {K A : Type} [Field K] [DecidableEq K] {m n k : ℕ}

def determinant (a b c d : Term K A K) := (a.mul d).sub (b.mul c)

def corner (b : Term K A (Buffer K m n k)) (u v : Term K A (Fin m))
    (p q : Term K A (Fin n)) :=
  determinant (read b u p) (read b u q) (read b v p) (read b v q)

theorem corner_val (b : Term K A (Buffer K m n k)) (u v : Term K A (Fin m))
    (p q : Term K A (Fin n)) (x : A) :
    (corner b u v p q).val x = minor (value (b.val x)) (u.val x) (v.val x) (p.val x) (q.val x) := by
  simp only [corner,determinant,sub,mul,read_val]
  rfl

def form : Term K (Call K m n k) (Update K m n) :=
  let b : Term K (Call K m n k) (Buffer K m n k) := fst
  let u : Term K (Call K m n k) (Fin m) := snd.left.left
  let v : Term K (Call K m n k) (Fin m) := snd.left.right
  let p : Term K (Call K m n k) (Fin n) := snd.right.left
  let q : Term K (Call K m n k) (Fin n) := snd.right.right
  let w := (corner b u v p q).inv
  pair (tab ((corner b.up snd v.up p.up q.up).mul w.up)) <|
    pair (tab ((corner b.up u.up snd p.up q.up).mul w.up)) <|
    pair (tab (read b.up u.up snd)) (tab (read b.up v.up snd))

def insert : Term K (Call K m n k) (Buffer K m n (k+2)) :=
  (fst.pair form).pipe attachCode

theorem form_val (b : Buffer K m n k) (u v : Fin m) (p q : Fin n) :
    form.val (b,(u,v),p,q) = patch (value b) u v p q := by
  simp only [form,pair,tab,mul,inv,up,pipe,read_val,corner_val,patch]
  unfold alpha beta
  simp only [div_eq_mul_inv]
  rfl

theorem insert_val (b : Buffer K m n k) (u v : Fin m) (p q : Fin n) :
    value (insert.val (b,(u,v),p,q)) = reduce (value b) u v p q := by
  change value (attachCode.val (b,form.val (b,(u,v),p,q))) = _
  rw [form_val,attachCode_val,attach_patch]

def get : Term K (Buffer K m n k × Fin m × Fin n) K :=
  read fst snd.left snd.right

theorem get_val (b : Buffer K m n k) (i : Fin m) (j : Fin n) :
    get.val (b,i,j) = value b i j := read_val _ _ _ _

def subtract : Term K (Mat K m n × Mat K m n) (Mat K m n) :=
  tab <| tab <| (fst.up.up.cell snd.up snd).sub (snd.up.up.cell snd.up snd)

theorem subtract_val (a b : Mat K m n) (i : Fin m) (j : Fin n) :
    subtract.val (a,b) i j = a i j - b i j := rfl

end FastLDMI.Blocking.Root.Buffer
