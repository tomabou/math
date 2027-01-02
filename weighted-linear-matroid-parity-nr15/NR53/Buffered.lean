import NR53.Narrow

/-! Delayed outer products, equally usable for either orientation
of a numerical panel. The two lists contain ordinary array handles. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Buffered
open Finset
variable {F : Type} [Field F] {r w a b x y i j : ℕ}

abbrev Panel (F : Type) := ℕ × Grid F × Grid F × Grid F

def fresh (A : Grid F) : Panel F :=
  (0,A,Formula.zeroGrid F,Formula.zeroGrid F)

def atEntry (m : Panel F) (i j : ℕ) :=
  m.2.1 i j - ∑ k : Fin m.1, m.2.2.1 k.val i * m.2.2.2 k.val j

def append (m : Panel F) (u v : Mem F) : Panel F :=
  (m.1+1,m.2.1,store m.2.2.1 m.1 u,store m.2.2.2 m.1 v)

@[simp] theorem at_fresh (A : Grid F) (i j : ℕ) :
    atEntry (fresh A) i j = A i j := by simp [atEntry,fresh,Formula.zeroGrid]

theorem at_append (m : Panel F) (u v : Mem F) (i j : ℕ) :
    atEntry (append m u v) i j = atEntry m i j - u i * v j := by
  unfold append atEntry
  dsimp only
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc,Fin.val_last,store_same,sub_add_eq_sub_sub]
  congr 1
  congr 1
  exact sum_congr rfl fun k _ => by rw [store_other _ _ k.isLt.ne,store_other _ _ k.isLt.ne]

def transJob (m : Panel F) (r : ℕ) : Job F :=
  ((r,m.1),rectangle r m.1 (fun i j => m.2.2.1 j i),m.2.2.2)

def flush (m : Panel F) (r w : ℕ) : Panel F :=
  let Q := wide (transJob m r) w
  fresh (rectangle r w (fun i j => m.2.1 i j - Q i j))

theorem at_flush (m : Panel F) (u : i < r) (v : j < w) :
    atEntry (flush m r w) i j = atEntry m i j := by
  rw [flush,at_fresh]
  simp only [rectangle,wide,transJob]
  simp only [tab,u,v,↓reduceIte,dot,atEntry]
  congr 1
  exact sum_congr rfl fun k _ => by simp [k.isLt]

def coeff (u v : Mem F) (a b i j : ℕ) :=
  (u i * v j - u j * v i) / (u a * v b - u b * v a)

def correction (m : Panel F) (u v l h : Mem F) (r a b : ℕ) :=
  append (append m (tab 0 r (fun i => coeff u v a b i b)) l)
    (tab 0 r (fun i => coeff u v a b a i)) h

def rowAt (m : Panel F) (w i : ℕ) := tab 0 w (atEntry m i)
def colAt (m : Panel F) (r j : ℕ) := tab 0 r (fun i => atEntry m i j)

def pivot (m : Panel F) (r w a b x y : ℕ) :=
  correction m (colAt m r x) (colAt m r y) (rowAt m w a) (rowAt m w b) r a b

theorem at_pivot (m : Panel F) (u : i < r) (v : j < w) (ha : a < r) (hb : b < r) (x y : ℕ) :
    atEntry (pivot m r w a b x y) i j = atEntry m i j -
      ((atEntry m i x * atEntry m b y - atEntry m b x * atEntry m i y) /
      (atEntry m a x * atEntry m b y - atEntry m b x * atEntry m a y)) * atEntry m a j -
      ((atEntry m a x * atEntry m i y - atEntry m i x * atEntry m a y) /
      (atEntry m a x * atEntry m b y - atEntry m b x * atEntry m a y)) * atEntry m b j := by
  simp only [pivot,correction,at_append,tab,u,v,↓reduceIte,coeff,colAt,rowAt,ha,hb]

theorem at_transpose (m : Panel F) (u : i < r) (v : j < w) (ha : a < r) (hb : b < r) (x y : ℕ) :
    atEntry (pivot m r w a b x y) i j = atEntry m i j -
      ((atEntry m a j * atEntry m b y - atEntry m a y * atEntry m b j) /
      (atEntry m a x * atEntry m b y - atEntry m a y * atEntry m b x)) * atEntry m i x -
      ((atEntry m a x * atEntry m b j - atEntry m a j * atEntry m b x) /
      (atEntry m a x * atEntry m b y - atEntry m a y * atEntry m b x)) * atEntry m i y := by
  rw [at_pivot m u v ha hb, mul_comm (atEntry m b x) (atEntry m a y)]
  ring

end NR53.Buffered
