import NR53.RatioUnit
import NR53.NestedBook

/-! Cost of encoding real and auxiliary coordinates, solving all prefix problems and reading the answers in the original order. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Nested
open Module Matrix Finset Skew Wedge Wedge.Spin Elim Elim.Priced.Leading

section
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {s : ℝ}
namespace Book
variable (x : ι → Book F) (pos : ∀ i, 0 < (x i).d) (widths : ∀ i, (x i).d ≤ (x i).width)

def cost (s : ℝ) (x : Book F) := WideChoice.tariff s x.d x.width
variable (hs : 2 < s)
include hs pos widths

theorem paid_matrix :
    Paid F x (fun i => (x i).matrix) (fun i => cost s (x i)) := by
  have v := Fixed.var (F:=F) (X:=Book F)
  have u := Fixed.var (F:=F) (X:=(Book F × ℕ) × ℕ)
  have y := u.fst.fst
  have i := u.fst.snd
  have j := u.snd
  have g := y.snd.fst.fst
  have l := y.snd.fst.snd.fst
  have f := y.snd.snd.snd
  have a := g.get i
  have b := g.get j
  have z := Fixed.lit (F:=F) (X:=(Book F × ℕ) × ℕ) 0
  have o := Fixed.lit (F:=F) (X:=(Book F × ℕ) × ℕ) 1
  have r := Fixed.by_test (b.eq (.num 0)) ((y.snd.snd.fst.get i).get (l.get j))
    (Fixed.by_test (b.eq (.num 1)) (z.sub ((f.get j).get (l.get i))) z)
  have h := Fixed.by_test (b.eq (.num 0)) ((f.get i).get (l.get j))
    (Fixed.by_test (b.eq (.num 2)) (Fixed.by_test ((i.inc (.num 1)).eq j) o z) z)
  have p := Fixed.by_test (b.eq (.num 1)) (Fixed.by_test ((j.inc (.num 1)).eq i)
    (z.sub o) z) z
  have c := Fixed.by_test (a.eq (.num 0)) r (Fixed.by_test (a.eq (.num 1)) h p)
  exact Fixed.payRect v.fst.fst v.fst.fst c x (WideChoice.enough_time pos widths hs.le)
    (fun i => WideChoice.box (pos i) ((pos i).trans_le (widths i)) hs.le le_rfl (widths i))

theorem paid_kernels (P : ProductSpec F s (fun n b => b ≤ n)) :
    Paid F x (fun i => (x i).kernels) (fun i => cost s (x i)) := by
  have a := Paid.input (F:=F) (a:=x) (T:=fun i => cost s (x i))
  apply (a.fst.fst.pair (paid_matrix x pos widths hs)).seq
  apply (Elim.Priced.Leading.paid P hs (fun i => (x i).d) _ pos).mono
  intro i
  exact WideChoice.power (pos i) (widths i) hs.le

theorem paid_parts :
    Paid F (fun i => (x i,(x i).kernels)) (fun i => (x i).parts) (fun i => cost s (x i)) := by
  have v := Fixed.var (F:=F) (X:=Book F × Result F)
  have u := Fixed.var (F:=F) (X:=((Book F × Result F) × ℕ) × ℕ)
  have y := u.fst.fst
  have k := u.fst.snd.inc (.num 1)
  have c := Fixed.by_test ((y.fst.snd.fst.fst.get u.snd).eq (.num 0))
    (Fixed.by_test (u.snd.lt k) ((y.snd.snd.get k).get u.snd) (.lit 0)) (.lit 0)
  exact Fixed.payRect v.fst.fst.fst v.fst.fst.fst c _ (WideChoice.enough_time pos widths hs.le)
      (fun i => WideChoice.box (pos i) ((pos i).trans_le (widths i)) hs.le le_rfl (widths i))

end Book
end

/-! Lifting all kernel responses to all original axes by one rectangular product plus a scalar choice on each entry. -/
section
variable {F I J H : Type} [Field F] [DecidableEq I]
  {k n t : ℕ}
variable {x : Book F} {A : Form F (I → F)} {X : List I} {f : Dual F (I → F)}
  {ref : I → Fin x.width} {e : Sites X J ≃ Fin (k+1)}
namespace Chain
variable (h : Chain x A X f ref e)
variable [DecidableEq F]

def vector (x : Book F) (e : Sites X J ≃ Fin (k+1)) :=
  fun i : Option (Chosen X) => x.kernels.2 (k+1) (e (.inl i)).val

include h

theorem sum (i : I) : x.images k (ref i).val =
    -∑ j : Chosen X, physical A i j.val * vector x e (some j) := by
  let r := fun j : Chosen X => e (.inl (some j))
  let m : Chosen X → Fin x.d := fun j => Fin.castLE h.len (r j)
  have u : Function.Injective m := by
    intro a b w
    have z : r a = r b := Fin.ext (congrArg (@Fin.val x.d) w)
    exact Option.some.inj (Sum.inl.inj (e.injective z))
  rw [Book.images,wide,rectangle_in _ h.len (ref i).isLt,dot,← sum_neg_distrib]
  change (∑ l : Fin x.d, x.parts k l.val * x.contact l.val (ref i).val) = _
  symm
  apply Fintype.sum_of_injective m u
  · intro l a
    suffices x.parts k l.val = 0 from by rw [this,zero_mul]
    rw [Book.parts,rectangle_in _ h.len l.isLt]
    by_cases b : l.val < k+1
    · obtain ⟨v,z⟩ := e.surjective ⟨_,b⟩
      have q : (e v).val = l.val := congrArg (@Fin.val (k+1)) z
      rw [← q]
      rcases v with (_|j)|(j|j)
      · simp [h.first,h.target]
      · exact (a ⟨j,Fin.ext q⟩).elim
      · simp [h.head]
      · simp [h.foot]
    · simp [b]
  · intro j
    rw [Book.parts,rectangle_in _ h.len (m j).isLt]
    change -(_ * _) = (if x.tag (r j).val = 0 then
      if (r j).val < k+1 then x.kernels.2 (k+1) (r j).val else 0 else 0) * x.contact (r j).val _
    rw [ite_eq_left (h.real j),ite_eq_left (r j).isLt]
    unfold r
    rw [h.base,show physical A j.val i = -physical A i j.val from A.skew _ _,mul_neg,mul_comm]
    rfl

theorem lifted (i : I) : x.result k (ref i).val = raised A X f (vector x e) i := by
  rw [Book.result,rectangle_in _ h.len (ref i).isLt,raised]
  by_cases a : i ∈ X
  · rw [dite_eq_left a,h.loc ⟨i,a⟩,ite_eq_left (e _).isLt]
    rfl
  · rw [dite_eq_right a,ite_eq_right (not_lt.mpr (h.absent i a)),h.signal,h.sum,
      sub_eq_add_neg,vector,h.first]

end Chain
end

/-! The prefix ending at a first slot is, after reindexing, exactly its odd test matrix augmented by completed pairs. -/
section
variable {F I J H : Type} [Field F] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Fintype H] {k n t : ℕ}

section
variable {x : Book F} {A : Form F (I → F)} {X : List I} {f : Dual F (I → F)}
  {ref : I → Fin x.width} {e : Sites X J ≃ Fin (k+1)}
namespace Chain
variable (h : Chain x A X f ref e)

def couplings (x : Book F) (ref : I → Fin x.width) (e : Sites X J ≃ Fin (k+1)) :
    Matrix J (Option (Chosen X)) F :=
  Matrix.of fun j i => match i with
    | none => 0
    | some v => x.column (e (.inr (.inl j))).val (ref v.val).val

include h

omit [Fintype I] [Fintype J] [DecidableEq J] in
theorem small (v : Sites X J) : (e v).val < x.d := (e v).isLt.trans_le h.len

omit [Fintype I] [Fintype J] [DecidableEq J] in
theorem order (a b : J) :
    (e (.inr (.inl a))).val+1 = (e (.inr (.inr b))).val ↔ a = b := by
  rw [h.follows,Fin.val_inj,e.injective.eq_iff,Sum.inr.injEq,Sum.inr.injEq]

omit [Fintype I] [Fintype J] in
theorem encoded :
    (block (k+1) (k+1) x.matrix).submatrix e e =
      addPairs (oddMatrix A X f) (couplings x ref e) := by
  have p (i j : Sites X J) :
      block (k+1) (k+1) x.matrix (e i) (e j) = x.entry (e i).val (e j).val :=
    rectangle_in _ (h.small i) (h.small j)
  have d (b : J) : k+1 ≠ (e (.inr (.inr b))).val := (e _).isLt.ne'
  ext (i|i|i) (u|u|u)
  · cases i <;> cases u <;> simp [p,Book.entry,h.first,h.real,h.target,h.label,
      h.base,h.signal,addPairs,oddMatrix,border,corner]
  · cases i <;> simp [p,Book.entry,h.first,h.real,h.target,h.head,h.label,addPairs,couplings]
  · cases i <;> simp [p,Book.entry,h.first,h.real,h.target,h.foot,d,addPairs]
  · cases u <;> simp [p,Book.entry,h.first,h.real,h.target,h.head,h.label,addPairs,couplings]
  · simp [p,Book.entry,h.head,addPairs]
  · simp [p,Book.entry,h.head,h.foot,h.order,addPairs,one_apply]
  · cases u <;> simp [p,Book.entry,h.first,h.real,h.target,h.foot,d,addPairs]
  · simp [p,Book.entry,h.head,h.foot,h.order,addPairs,one_apply,eq_comm]
    split <;> simp
  · simp [p,Book.entry,h.foot,addPairs]

end Chain
end

/-! Each target row of the common output is the correct new pivot functional in original coordinates, up to a unit independent of the coordinate. -/

end

/-! P.15. One program for a whole chain of nested restrictions with different test rows. Its inputs include the real slots and the old pivot columns. -/
section
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {s : ℝ}
namespace Book

theorem paid (P : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 < s)
    (x : ι → Book F) (pos : ∀ i, 0 < (x i).d) (widths : ∀ i, (x i).d ≤ (x i).width) :
    Paid F x (fun i => (x i).result) (fun i => cost s (x i)) := by
  let z := fun i => (x i,(x i).kernels)
  let T := fun i => cost s (x i)
  have a := Paid.input (F:=F) (a:=z) (T:=T)
  have b := paid_parts x pos widths hs
  have m := a.fst.fst.fst
  have p := (((m.pair m).pair (b.pair a.fst.snd.snd.fst)).pair a.fst.fst.snd).seq
    (WideChoice.multiply P hs.le (fun i => (((x i).d,(x i).d),(x i).parts,(x i).contact))
      (fun i => (x i).width) pos widths (fun _ => le_rfl))
  let W := (Book F × Result F) × Grid F
  have v := Fixed.var (F:=F) (X:=W)
  have u := Fixed.var (F:=F) (X:=(W × ℕ) × ℕ)
  have y := u.fst.fst
  have l := y.fst.fst
  have e := (l.snd.fst.snd.snd.get u.snd)
  have r := u.fst.snd.inc (.num 1)
  have t := y.fst.snd.snd.get r
  have g := Fixed.by_test (e.lt r) (t.get e)
    (((t.get u.fst.snd).mul ((l.snd.snd.snd.get u.fst.snd).get u.snd)).add
      ((y.snd.get u.fst.snd).get u.snd))
  apply (Paid.input.pair (paid_kernels x pos widths hs P)).seq
  exact (a.pair p).seq (Fixed.payRect v.fst.fst.fst.fst v.fst.fst.fst.snd g _
    (WideChoice.enough_time pos widths hs.le) (fun i => WideChoice.panel (pos i) (widths i) hs.le))

end Book
end

end NR53.Nested
