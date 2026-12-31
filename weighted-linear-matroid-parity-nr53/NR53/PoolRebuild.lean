import NR53.PoolSides
import NR53.RatioComputation

/-! The post-substitution matrix in row-first order. The two off-diagonal blocks have opposite signs, including in characteristic two. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Substitute
open Matrix Finset Skew Wedge Wedge.Recover
variable {F Y : Type} [Field F]
namespace Pool
variable {x : Pool F} {j N : ℕ} {z v : Mem F} {d : F}
variable {r : Pool F} {E : Grid F} {o : Results F Y}
  {n : ℕ}

section

def finalTable (x r : Pool F) (E : Grid F) (o : Results F Y) : Grid F :=
  applyTo x.n x.t 0 x.o (collapse x.t r.t x.n r.o E o.2) o.1

def biGrid (n : ℕ) (D : Grid F) := rectangle (n+n) (n+n) fun i j =>
  if i<n then (if j<n then 0 else D (j-n) i)
  else if j<n then -(D (i-n) j) else 0

theorem final_eq (x r : Pool F) (E : Grid F) (o : Results F Y) :
    block x.n x.n (x.finalTable r E o) =
      (table x.n x.t r.t x.o r.o E o.1 o.2)ᵀ := by
  rw [finalTable,applied]
  exact row_eq .. 

theorem biGrid_eq (n : ℕ) (D : Grid F) :
    (block (n+n) (n+n) (biGrid n D)).submatrix
      (finSumFinEquiv (m:=n) (n:=n)) finSumFinEquiv = biForm (block n n D)ᵀ := by
  rw [biGrid,block_rect]
  ext (i|i) (j|j) <;>
    simp [biForm,block,i.isLt,j.isLt]

def slot {K : Type} (e : Fin n ⊕ Fin n ≃ K) :=
  e.symm.trans finSumFinEquiv

variable {K Z : Type} [AddCommGroup Z] [Module F Z] {A : Form F Z}
  {U W : Mem Z} {m : K → Z} {e : Fin x.n ⊕ Fin x.n ≃ K}

theorem Display.matrix [Fintype K] (g : Display x r U W A E) (s : Shows x r U W e o.1 o.2 m) :
    (block (x.n+x.n) (x.n+x.n) (biGrid x.n (x.finalTable r E o))).submatrix
      (slot e) (slot e) = A.table m := by
  have h : (A.table m).submatrix e e = biForm (table x.n x.t r.t x.o r.o E o.1 o.2) := by
    have u (i j) := g.contacts.cell i j (s.left i) (s.right j)
    ext (i|i) (j|j)
    · exact (s.left i).orthogonal (s.left j) g.left
    · exact (u i j).symm
    · exact ((A.table_alt m).entry _ _).trans (congrArg Neg.neg (u j i).symm)
    · exact (s.right i).orthogonal (s.right j) g.right
  rw [show ⇑(slot e) = ⇑finSumFinEquiv ∘ e.symm from rfl,← submatrix_submatrix,
    biGrid_eq,final_eq,transpose_transpose,← h,submatrix_submatrix]
  ext i j
  simp

end

/-! The physical output directions are read directly from the earned payloads. Only the two gate columns are all zero. -/
section

abbrev Tags := (ℕ × ℕ) × Mem ℕ
def liftAt (n : ℕ) (o : Results F Y) (j : ℕ) :=
  if j < n then o.1 j else o.2 (j-n)

def projectAt (t : Tags) (n : ℕ) (o : Results F Y) (i j : ℕ) :=
  if t.2 j = 0 then (0:F)
  else if t.2 j = 1 then (liftAt n o j).2.2.1 i
  else if t.2 j = 2+i then 1 else 0

omit [Field F] in
theorem pick {K : Type} (e : Fin n ⊕ Fin n ≃ K) (o : Results F Y) (k : K) :
    liftAt n o (slot e k).val = Meaning.get e o k := by
  unfold Meaning.get slot liftAt
  rw [Equiv.trans_apply]
  cases e.symm k with
  | inl i => simp [i.isLt]
  | inr i => simp

variable {V : Type} [DecidableEq V] {c : Channels F Y V N}
  {e : Fin n ⊕ Fin n ≃ Gates V}
  {t : Tags}

structure Labeled (c : Channels F Y V N) (e : Fin n ⊕ Fin n ≃ Gates V) (t : Tags) : Prop where
  test : t.1.1 = (slot e none).val
  source : t.1.2 = (slot e (some none)).val
  off1 : t.2 t.1.1 = 0
  off2 : t.2 t.1.2 = 0
  anchor : ∀ i, t.2 (slot e (some (some (i,false)))).val = 2+(c.pin i).val
  varying : ∀ i, t.2 (slot e (some (some (i,true)))).val = 1

theorem Labeled.read (l : Labeled c e t) (o : Results F Y) (i : Fin N) (j : Gates V) :
    projectAt t n o i.val (slot e j).val =
      Cofactor.back (c.vec (c.internal.returned e o)) i j := by
  rcases j with _|(_|⟨k,_|_⟩)
  · simp [projectAt,← l.test,l.off1,Cofactor.back]
  · simp [projectAt,← l.source,l.off2,Cofactor.back]
  · have a : 2+(c.pin k).val ≠ 0 := by omega
    have b : 2+(c.pin k).val ≠ 1 := by omega
    simp [projectAt,l.anchor,b,Cofactor.back,Channels.vec,axis,Pi.single_apply,Fin.ext_iff,eq_comm]
  · rw [projectAt,l.varying,ite_eq_right (by decide),ite_eq_left rfl,pick]
    rfl

end

end Pool

end NR53.Substitute
