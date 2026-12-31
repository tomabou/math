import PITShape
import PITPack

/-!
# Materializing the identity and zero blocks

Only individual Boolean flags, scalar cells and addresses are inspected.
The initial matrix and every variable coefficient are built separately.
-/

noncomputable section
set_option autoImplicit false
namespace BoundedRank.PIT
open Algorithm

variable {F : Type} [Field F] [Height F] {s m n : ℕ}

lemma fill_bound {H : ℕ} {A : Mat m m F} (h : MBound H A) (u : Flags m) (b : Bool) :
    MBound H (fill u b A) := by
  intro i j
  simp only [fill,Matrix.of_apply]
  split_ifs <;> first | exact h _ _ | simp

lemma pad_bound {H : ℕ} {q : Problem s m n F} (h : BatchBound H q.2) :
    BatchBound H (pad q) :=
  fun j => ⟨(h j).1,fill_bound (h j).2.1 _ _,fun i => fill_bound ((h j).2.2 i) _ _⟩

def fillCost (m : ℕ) := (m*m+1)*46

def padCost (s m n : ℕ) :=
  let a := 15+fillCost m+1
  let b := (n+1)*(22+fillCost m+1+1+2)
  (s+1)*(7+(a+b+1)+1+1+2)

def certFill (b : Bool) :
    Cert F (fun _ : Flags m × Mat m m F => True)
      (fun q => fill q.1 b q.2) (fillCost m) := by
  let P (_ : Flags m × Mat m m F) := True
  let Q (v : (Flags m × Mat m m F) × Fin m × Fin m) := P v.1
  let x := Cert.id (F := F) (P := Q)
  let i := x.snd.fst
  let j := x.snd.snd
  let u := x.fst.fst
  let a := x.fst.snd.getM i j
  let inside := (u.read j).branch (a.restrict fun _ h => h.1) Cert.zero
  let diag := (i.eqI j).branch Cert.one Cert.zero
  let outside := (Cert.bool (F := F) (P := Q) b).branch (diag.restrict fun _ h => h.1) Cert.zero
  let body := (u.read i).branch (inside.restrict fun _ h => h.1)
    (outside.restrict fun _ h => h.1)
  exact (Cert.mat (P := P) (f := fun q => fill q.1 b q.2)
    (body.congr (by intro v _; simp [fill]))).weaken (by
      rw [Fintype.card_fin]
      exact le_rfl)

def certPad (F : Type) [Field F] [Height F] (s m n : ℕ) :
    Cert F (fun _ : Problem s m n F => True) pad (padCost s m n) := by
  let P (_ : Problem s m n F) := True
  let Q (v : Problem s m n F × Fin s) := P v.1
  let x := Cert.id (F := F) (P := Q)
  let u := x.fst.fst.read x.snd
  let p := x.fst.snd.read x.snd
  let a := (u.pair p.snd.fst).thenDo (certFill true) (fun _ _ => trivial)
  let y := Cert.id (F := F) (P := fun v : (Problem s m n F × Fin s) × Fin n => Q v.1)
  let v := y.fst.fst.fst.read y.fst.snd
  let w := (y.fst.fst.snd.read y.fst.snd).snd.snd.read y.snd
  let mat := (v.pair w).thenDo (certFill false) (fun _ _ => trivial)
  let arr := Cert.tab (P := Q) (f := fun q => (pad q.1 q.2).2.2) mat
  let op := p.fst.pair (a.pair arr)
  exact (Cert.tab (P := P) (f := pad) op).weaken (by
    simp only [Fintype.card_fin,Index.width_fin,padCost]
    exact le_rfl)

theorem poly_padCost {U : Type} {size M N : U → ℕ} (s : ℕ)
    (hm : PBound size M) (hn : PBound size N) :
    PBound size (fun u => padCost s (M u) (N u)) := by
  let c := fun k => PBound.const (s := size) k
  have f := ((hm.mul hm).add (c 1)).mul (c 46)
  have a := ((c 15).add f).add (c 1)
  have b := (hn.add (c 1)).mul (((((c 22).add f).add (c 1)).add (c 1)).add (c 2))
  exact (c (s+1)).mul (((((c 7).add ((a.add b).add (c 1))).add (c 1)).add (c 1)).add (c 2))

end BoundedRank.PIT
