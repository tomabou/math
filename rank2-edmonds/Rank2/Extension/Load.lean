import Rank2.Extension.Adapter
import Rank2.Extension.Symbols

/-! Loading the encoded input of the compressed problem. All entries of
the finite-field matrices are read from the residue table individually. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Extension
open Run

variable {I K L : Type} [Fintype I] [DecidableEq I] [Field K] [Field L]
  [DecidableEq K] [DecidableEq L] {s : Spectrum I K L} {w : ℕ} {k : Kernels I}
  {A B C : Wire}
open Matrix Code


abbrev Request (d m : ℕ) := Both (Point d) (Buf m)
abbrev Reply (m : ℕ) := Both Index (Mask m)
abbrev Procedure (d m : ℕ) := Code (Request d m) (Reply m)
abbrev Standalone (m : ℕ) := Code (Buf m) (Reply m)

variable {d m : ℕ}

def residues (d : ℕ) (K : Type) [Field K] : Fin d → K := fun i => i.val

def ground (I : Type) [Fintype I] [DecidableEq I] (p : Code A Scalar) :
    Code A (Block I) := matrix fun i j => if i = j then p else .lit false

def putMatrix (I : Type) [Fintype I] [DecidableEq I] (p : Code A (Mat (Line m) (Line m))) :
    Code A (encode I (Mat (Line m) (Line m))) :=
  .tab fun i => .tab fun j => ground I (get p i j)

def putCore (I : Type) [Fintype I] [DecidableEq I] (m : ℕ) :
    Code (Buf m) (encode I (Buf m)) :=
  .pair (putMatrix I .fst) (.pair (putMatrix I (.seq .snd .fst))
    (putMatrix I (.seq .snd .snd)))

def tabCore (I : Type) [Fintype I] [DecidableEq I] (B : Basic m K) :
    (encode I (Buf m)) K :=
  (fun a b => Matrix.scalar I (B.D a b),
   fun a b => Matrix.scalar I (B.E a b),
   fun a b => Matrix.scalar I (B.Z a b))

def cellW (h : ℕ) := matCost h h 4
def gridW (m h : ℕ) := matCost (m*2) (m*2) (cellW h)
def loadW (m d h : ℕ) := cellW h + (d*(cellW h+2) + 3*gridW m h)

theorem ground_eval {p : Code A Scalar} {x : A K} {a : K} (hp : Eval p x a 4) :
    Eval (ground I p) x (Matrix.scalar I a) (cellW (Fintype.card I)) := by
  apply Eval.table
  intro i
  apply Eval.table
  intro j
  by_cases e : i = j
  · simp only [e,↓reduceIte,Matrix.scalar_apply, Matrix.diagonal_apply_eq]
    exact hp
  · simp [Eval,exec,e,Matrix.scalar_apply,Code.run,Run.step]

theorem putMatrix_eval {p : Code A (Mat (Line m) (Line m))} {x : A K}
    {M : Matrix (Line m) (Line m) K} (hp : Eval p x M 0) :
    Eval (putMatrix I p) x (fun a b => Matrix.scalar I (M a b))
      (gridW m (Fintype.card I)) := by
  unfold gridW
  rw [← line_size]
  apply Eval.table
  intro i
  apply Eval.table
  intro j
  apply ground_eval
  unfold Eval exec at *
  simp only [Code.get,atIdx,Code.run,bind_val,bind_work,Run.step,hp.1]
  exact ⟨trivial,by have := hp.2; omega⟩

theorem putCore_eval (B : Basic m K) :
    Eval (putCore I m) B.buf (tabCore I B) (3*gridW m (Fintype.card I)) := by
  have h₁ : Eval (.fst : Code (Buf m) _) B.buf B.D 0 := ⟨rfl,le_rfl⟩
  have h₂ : Eval (.seq .snd .fst : Code (Buf m) _) B.buf B.E 0 := ⟨rfl,le_rfl⟩
  have h₃ : Eval (.seq .snd .snd : Code (Buf m) _) B.buf B.Z 0 := ⟨rfl,le_rfl⟩
  exact ((putMatrix_eval (I := I) h₁).pair ((putMatrix_eval h₂).pair
    (putMatrix_eval h₃))).weak (by omega)

omit [DecidableEq K] [DecidableEq L] in
theorem tabCore_rel (B : Basic m K) {f : K →+* L} (hs : Ground s f) (i : I) :
    Rel s i (Buf m) (tabCore I B) (B.map f).buf :=
  ⟨fun _ _ => hs _ i,fun _ _ => hs _ i,fun _ _ => hs _ i⟩


variable (T : Fin d → Sq I ℕ) (ht : ∀ a i j, T a i j < d)

def putSymbols (ht : ∀ a i j, T a i j < d) :
    Code (Point d) (encode I (Point d)) :=
  .tab fun a => matrix fun i j => atIdx .arg ⟨T a i j,ht a i j⟩

omit [DecidableEq I] in
theorem symbols_eval :
    Eval (putSymbols T ht) (residues d K) (fun a => rebase (T a) K)
      (d*(cellW (Fintype.card I)+2)) := by
  conv_rhs => rw [← Fintype.card_fin d]
  apply Eval.table
  intro a
  apply Eval.table
  intro i
  apply Eval.table
  intro j
  exact ⟨rfl,show 2 ≤ 4 by decide⟩

def load (ht : ∀ a i j, T a i j < d) (m : ℕ) :
    Code (Request d m) (Both (Block I) (encode I (Request d m))) :=
  .pair (numeral I true) (.pair (.seq .fst (putSymbols T ht)) (.seq .snd (putCore I m)))

theorem load_eval (B : Basic m K) :
    Eval (load T ht m) (residues d K,B.buf)
      ((1 : Sq I K), (fun a => rebase (T a) K),tabCore I B)
      (loadW m d (Fintype.card I)) := by
  have h : Eval (numeral I true : Code (Request d m) _) (residues d K,B.buf)
      (1 : Sq I K) (cellW (Fintype.card I)) := by
    apply Eval.table
    intro i
    apply Eval.table
    intro j
    simp [Eval,exec,Code.run,Run.step,Matrix.one_apply]
  have h₁ : Eval (.fst : Code (Request d m) _) (residues d K,B.buf) (residues d K) 0 :=
    ⟨rfl,le_rfl⟩
  have h₂ : Eval (.snd : Code (Request d m) _) (residues d K,B.buf) B.buf 0 :=
    ⟨rfl,le_rfl⟩
  exact (h.pair ((h₁.seq (symbols_eval T ht)).pair (h₂.seq (putCore_eval (I := I) B)))).weak
    (by unfold loadW; omega)

end Rank2.Extension
