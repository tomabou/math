import WLMI.ThreadBits.Products

/-! # Threaded matrix transfer and the scalar base case -/
noncomputable section
namespace WLMI.ThreadBits.Inverse
open History Twin Height Gauss
variable {K : Type} [Field K] [DecidableEq K] (C : Machine K)
variable {r n m s a t k u : ℕ} {c d : Twin.Tree} {x y z : V}

abbrev matLink (m n : ℕ) := vec (Fin m) (vec (Fin n) C.link)

theorem left (x y : V) : Runs C k (.atom .fst) (.prod x y) x :=
  ⟨C.free rfl,C.out_fst _⟩

theorem right (x y : V) : Runs C k (.atom .snd) (.prod x y) y :=
  ⟨C.free rfl,C.out_snd _⟩

theorem copy (x : V) : Runs C k (.atom .copy) x x :=
  ⟨C.free rfl,C.out_copy _⟩

theorem zero (A : Sq K n) :
    Runs C k (tree (zeroCode (K:=K) (X:=Sq K n) (m:=n) (n:=n)).program)
      (C.matrix A) (C.matrix (0 : Sq K n)) :=
  ⟨C.free rfl,C.repr (p:=zeroCode)
      (Proofs.WLMI.Gauss.zeroCode C.link (matLink C n n)) A⟩

theorem add (X Y : Sq K n) :
    Runs C k (tree (addCode (K:=K) (m:=n) (n:=n)).program)
      (.prod (C.matrix X) (C.matrix Y)) (C.matrix (X+Y)) := by
  refine ⟨C.free ?_,C.repr (p:=addCode) (Proofs.WLMI.Gauss.addCode C.link) (X,Y)⟩
  rfl

theorem sub (X Y : Sq K n) :
    Runs C k (tree (subCode (K:=K) (m:=n) (n:=n)).program)
      (.prod (C.matrix X) (C.matrix Y)) (C.matrix (X-Y)) := by
  refine ⟨C.free ?_,C.repr (p:=subCode) (Proofs.WLMI.Gauss.subCode C.link) (X,Y)⟩
  rfl

theorem eye (X Y : Sq K n) :
    Runs C k (tree (eyeCode (K:=K) (X:=AB K n) (m:=n)).program)
      (.prod (C.matrix X) (C.matrix Y)) (C.matrix (1 : Sq K n)) := by
  refine ⟨C.free ?_,C.repr (p:=eyeCode)
    (Proofs.WLMI.Gauss.eyeCode C.link (Twin.pair (matLink C n n) (matLink C n n))) (X,Y)⟩
  rfl

theorem crop (A : Sq K (m+m)) (i j : Bool) :
    Runs C k (tree (partCode (K:=K) (m:=m) i j).program)
      (C.matrix A) (C.matrix (part i j A)) := by
  refine ⟨C.free ?_,C.repr (p:=_) (Proofs.WLMI.Gauss.partCode C.link i j) A⟩
  cases i <;> cases j <;> rfl

theorem paste (A : Sq K m) (i j : Bool) :
    Runs C k (tree (placeCode (K:=K) (m:=m) i j).program)
      (C.matrix A) (C.matrix (place i j A)) := by
  refine ⟨C.free ?_,C.repr (p:=_) (Proofs.WLMI.Gauss.placeCode C.link i j) A⟩
  cases i <;> cases j <;> rfl

theorem resize (A : Mat K m n) (i j : ℕ) :
    Runs C k (tree (MM.resizeCode (K:=K) (m:=m) (n:=n) i j).program)
      (C.matrix A) (C.matrix (Gauss.resize i j A)) := by
  refine ⟨C.free ?_,C.repr (p:=_) (Proofs.WLMI.MM.resizeCode C.link i j) A⟩
  rfl

theorem index (m i : ℕ) (x : V) :
    C.out (.atom (.index m i)) x = .nat i :=
  C.out_atom (o:=.index m i) rfl

theorem singleton (A : Sq K 1) (ha : Table C.g A k) :
    Runs C k (tree (small (K:=K)).code.program) (C.matrix A) (C.matrix (Gauss.scalar A)) := by
  refine ⟨?_,C.repr (p:=small.code) (Proofs.WLMI.Gauss.small C.link).choose A⟩
  apply C.table; intro i
  apply C.table; intro j
  apply C.inv
  · rfl
  · simp only [Gauss.cell,Model.Build.read,Model.Build.proj₁,Model.Build.pair,Model.Build.seq,
      Model.Build.atom,tree,instruction,C.out_pair,C.out_seq,C.out_read,C.out_fst,
      index,Value.fst,Value.snd,Value.natural]
    exact C.cells (X:=A) ha 0 0

end WLMI.ThreadBits.Inverse
