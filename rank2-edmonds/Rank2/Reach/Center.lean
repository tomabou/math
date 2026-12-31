import Rank2.Reach.Pack

/-! Re-evaluate the bordered pencil at a maximum and compute the
feedback that certifies its rank. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Reach
open Matrix Transfer Pencil Run Polynomial

variable {m d w : ℕ} {K I J : Type} [Field K]
variable {F : Type} [Field F] {A : Matrix Unit (Line m) K} {B : Matrix (Line m) (Line m) K}
  {D : Matrix (Line m) Unit K} {x y : Fin m → K}
local notation "T" => Line m
open Internal
open Code Elim
variable {G b h n p t r v : ℕ} [DecidableEq K] {g : Gauge K}
  {z : Fin d → K} {P Q : ℕ[X]}

abbrev FSize (m : ℕ) := Fin (side m)
abbrev PivotCode (m : ℕ) := Solve (FSize m) (FSize m)
abbrev BorderM (m : ℕ) := Rect (side m) (side m)
abbrev LMat (m : ℕ) := Mat (Line m) (Line m)

def blocks (d m : ℕ) : Code (Trial d m) (Rank2.Big (side m) (side m) m) :=
  .seq (.seq .fst .snd) stack

def value (d m : ℕ) : Code (Trial d m) (BorderM m) :=
  let e := blocks d m
  .call Cost.plusM (.seq e .fst) (times (times (.seq (.seq e .snd) .fst) (.seq .snd (diag m)))
    (.seq (.seq e .snd) .snd))

def minus (I J : Type) [Fintype I] [Fintype J] : Code (Mat I J) (Mat I J) :=
  .matrix fun i j => .sub (.lit false) (.get .arg i j)

def center (d : ℕ) (q : PivotCode m) : Code (Trial d m) (LMat m) :=
  let e := blocks d m
  let P := ((value d m).seq q).seq .snd
  .seq (times (times (.seq (.seq e .snd) .snd) P) (.seq (.seq e .snd) .fst)) (minus T T)

variable {a : Pack m K} {q : PivotCode m}

theorem blocks_ok (hw : Big m w) (ha : Low g h (Trial d m) ((z,a),x)) :
    Cost g (blocks d m) ((z,a),x) (base a,u a,Pencil.v a) w h := by
  have h₁ := (Cost.arg ha).left.right
  have ht : Cost g stack a (base a,u a,Pencil.v a) w h := by
    have he := stack_meets g a (size_pos m) (size_side m) (size_side m)
      (by simpa using size_line m)
    exact ⟨he.weaken (by have := thin hw; omega) (Nat.zero_le _),
      ha.1.2.1,fun i j => ha.1.2.2.1 j.1 i j.2,fun i j => ha.1.2.2.2 i.1 i.2 j⟩
  have hv : Cost g (.seq .fst .snd : Code (Trial d m) (Pack m)) ((z,a),x) a 0 h :=
    ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,ha.1.2⟩
  exact (hv.seq ht).weaken (by omega) (by omega)

def valueH (m h : ℕ) := h+dotH m (dotH m h (h+2)) h+3

theorem value_ok (hw : Big m w) (ha : Low g h (Trial d m) ((z,a),x)) :
    Cost g (value d m) ((z,a),x) (atPoint a (Support.all m) x) (7*w) (valueH m h) := by
  have he := blocks_ok hw ha
  have ht := size_line m
  have hj := size_fin m
  have hc : Cost g (.seq .snd (diag m) : Code (Trial d m) _) ((z,a),x) (scales x) w (h+2) := by
    have hh := Cost.snd (A:=Init d m) (B:=Point m) (g:=g) (h:=h) (z,a) ha.2
    exact (hh.seq (diag_ok hw (x:=x) (g:=g) (h:=h) ha.2)).weaken (by omega) (by omega)
  have hu := times_ok hw hj ht hj (times_ok hw hj ht ht he.right.left hc) he.right.right
  rw [atPoint_formula]
  exact (he.left.matAdd hu).weaken (by
    unfold Cost.plusW; have := area hw hj hj (le_refl 9); omega) le_rfl

theorem minus_ok [Fintype I] [Fintype J] (hw : Big m w) (hi : Fintype.card I ≤ dim m)
    (hj : Fintype.card J ≤ dim m) {L : Matrix I J K} (hl : Small g h L) :
    Cost g (minus I J) L (-L) w (h+5) := by
  have hc := Cost.arg (show Low g h (Mat I J) L from hl)
  refine Cost.weaken (Cost.matrix (w:=6) fun i j => ?_) (area hw hi hj (by decide)) le_rfl
  simpa using ((Cost.lit g (A:=Mat I J) L false).sub (hc.cell i j)).weaken
    le_rfl (by omega : 2+h+3 ≤ h+5)

def pivotH (m G h : ℕ) := solveH (dim m) (G*(4*dim m)) h
def centerH (m G h : ℕ) := dotH m (dotH m h (pivotH m G (valueH m h))) h + 5

theorem center_ok (hw : Big m w)
    (hq : Gauss q t (4*dim m) (G*(4*dim m))) (ha : Low g h (Trial d m) ((z,a),x)) :
    ∃ r P, Cost g (center d q) ((z,a),x) (feedback P (u a) (Pencil.v a)) (12*w+t)
      (centerH m G h) ∧ Pivot (atPoint a (Support.all m) x) r P := by
  have he := blocks_ok hw ha
  have ht := size_line m
  have hj := size_fin m
  obtain ⟨r,R,hr,_,hv⟩ := solve_expr (value_ok hw ha).expr hq hj
  have hp : Cost g (((value d m).seq q).seq .snd) ((z,a),x) R (7*w+t)
      (pivotH m G (valueH m h)) := ⟨hv.1,hv.2⟩
  have hu := times_ok hw ht hj ht (times_ok hw ht hj hj he.right.right hp) he.right.left
  exact ⟨r,R,(hu.seq (minus_ok hw ht ht hu.low)).weaken (by omega)
    (by unfold centerH; omega),hr⟩

end Rank2.Reach
