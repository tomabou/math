import Rank2.Internal.Tiny

/-! Elementary transfer predicates computed at a fixed width. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Frag
open Pencil Transfer

variable {A : Wire} {m : ℕ} {K : Type} [Field K] [DecidableEq K]
    {a : Left m K} {C : Mid m K} {b : Right m K} {x : A K}

structure Tableau (A : Wire) (m : ℕ) where
  lhs : Form A Unit (Line m)
  mid : Form A (Line m) (Line m)
  rhs : Form A (Line m) Unit

namespace Tableau
variable {e : Tableau A m}

structure Models (e : Tableau A m) (x : A K) (a : Left m K) (C : Mid m K) (b : Right m K) : Prop where
  lhs : ev e.lhs x = a
  mid : ev e.mid x = C
  rhs : ev e.rhs x = b

def extract (p : Code A (Instance m)) : Tableau A m :=
  ⟨.get (p.seq .fst),.get (p.seq (.seq .snd .fst)),.get (p.seq (.seq .snd .snd))⟩

theorem models_of {p : Code A (Instance m)} (hp : val p x = (a,C,b)) :
    (extract p).Models x a C b := by
  constructor <;> ext i j <;> simp [extract,ev,hp] <;> rfl

def colF (e : Tableau A m) (i : Fin m) : Form A (Fin 2) Unit :=
  fun p v => e.rhs (i,p) v
def rowF (e : Tableau A m) (i : Fin m) : Form A Unit (Fin 2) :=
  fun u p => e.lhs u (i,p)
def blockF (e : Tableau A m) (i j : Fin m) : Form A (Fin 2) (Fin 2) :=
  fun p q => e.mid (i,p) (j,q)

theorem Models.col (h : e.Models x a C b) (i : Fin m) :
    ev (e.colF i) x = Internal.col b i := by rw [← h.rhs]; rfl
theorem Models.row (h : e.Models x a C b) (i : Fin m) :
    ev (e.rowF i) x = Internal.row a i := by rw [← h.lhs]; rfl
theorem Models.block (h : e.Models x a C b) (i j : Fin m) :
    ev (e.blockF i j) x = Internal.block C i j := by rw [← h.mid]; rfl

def directF (e : Tableau A m) (i : Fin m) : Code A Scalar :=
  only (times (e.rowF i) (e.colF i))
def hitF (e : Tableau A m) (i j : Fin m) : Code A Scalar :=
  only (times (times (e.rowF i) (e.blockF i j)) (e.colF j))
def tripleF (e : Tableau A m) (i j k : Fin m) : Code A Scalar :=
  only (times (times (times (e.rowF i) (e.blockF i j)) (e.blockF j k)) (e.colF k))
def quadrupleF (e : Tableau A m) (i j k l : Fin m) : Code A Scalar :=
  only (times (times (times (times (e.rowF i) (e.blockF i j)) (e.blockF j k)) (e.blockF k l)) (e.colF l))

theorem Models.direct (h : e.Models x a C b) (i : Fin m) :
    val (e.directF i) x = Internal.direct a b i := by
  simp only [directF,val_only,ev_times,h.row,h.col,Internal.direct]
theorem Models.hit (h : e.Models x a C b) (i j : Fin m) :
    val (e.hitF i j) x = Internal.hit a C b i j := by
  simp only [hitF,val_only,ev_times,h.row,h.col,h.block,Internal.hit]
theorem Models.triple (h : e.Models x a C b) (i j k : Fin m) :
    val (e.tripleF i j k) x = Internal.triple a C b i j k := by
  simp only [tripleF,val_only,ev_times,h.row,h.col,h.block,Internal.triple]
theorem Models.quadruple (h : e.Models x a C b) (i j k l : Fin m) :
    val (e.quadrupleF i j k l) x = Internal.quadruple a C b i j k l := by
  simp only [quadrupleF,val_only,ev_times,h.row,h.col,h.block,Internal.quadruple]

def mixedF (e : Tableau A m) (i j : Fin m) : Code A Scalar := .add (e.hitF i j) (e.hitF j i)
def cubicF (e : Tableau A m) (i j : Fin m) : Code A Scalar :=
  .add (.add (e.tripleF i i j) (e.tripleF i j i)) (e.tripleF j i i)
def quarticF (e : Tableau A m) (i j : Fin m) : Code A Scalar :=
  .add (.add (.add (.add (.add (e.quadrupleF i i j j)
    (e.quadrupleF i j i j)) (e.quadrupleF i j j i)) (e.quadrupleF j i i j))
      (e.quadrupleF j i j i)) (e.quadrupleF j j i i)
def singleTest (e : Tableau A m) (i : Fin m) : Code A Flag :=
  both (.isZero (e.directF i)) (.isZero (e.hitF i i))
def pairTest (e : Tableau A m) (i j : Fin m) : Code A Flag :=
  both (.isZero (e.mixedF i j)) (both (.isZero (e.cubicF i j))
    (both (.isZero (e.cubicF j i)) (.isZero (e.quarticF i j))))
def localTest (e : Tableau A m) : Code A Flag :=
  every fun i => both (e.singleTest i) (every fun j => e.pairTest i j)

theorem Models.singleTest (h : e.Models x a C b) (i : Fin m) :
    val (e.singleTest i) x = true ↔ Single a C b i := by
  rw [Tableau.singleTest,val_both,val_isZero,val_isZero,h.direct,h.hit,
    decide_eq_true_eq,decide_eq_true_eq]
  exact ⟨fun hh => ⟨hh.1,hh.2⟩,fun hh => ⟨hh.first,hh.second⟩⟩

theorem Models.pairTest (h : e.Models x a C b) (i j : Fin m) :
    val (e.pairTest i j) x = true ↔ Pair a C b i j := by
  rw [Tableau.pairTest,val_both,val_both,val_both,val_isZero,val_isZero,val_isZero,val_isZero,
    decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq]
  simp only [mixedF,cubicF,quarticF,val_add,h.hit,h.triple,h.quadruple]
  exact ⟨fun hh => ⟨hh.1,hh.2.1,hh.2.2.1,hh.2.2.2⟩,fun hh => ⟨hh.ij,hh.iij,hh.ijj,hh.iijj⟩⟩

theorem Models.localTest (h : e.Models x a C b) :
    val e.localTest x = true ↔ Local a C b (Support.all m) := by
  rw [Tableau.localTest,val_every]
  constructor
  · intro he
    exact ⟨fun i _ => (h.singleTest i).mp ((val_both ..).mp (he i)).1,
      fun i j _ _ _ => (h.pairTest i j).mp ((val_every ..).mp ((val_both ..).mp (he i)).2 j)⟩
  · intro hl i
    rw [val_both,h.singleTest,val_every]
    exact ⟨hl.single i rfl,fun j => (h.pairTest ..).mpr (hl.two rfl rfl)⟩

end Tableau
end Rank2.Internal.Frag
