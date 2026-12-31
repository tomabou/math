import NR53.ChoiceFull

/-! P.6 in both orientations. After the rows have been fixed,
recompute the column table using their actual coefficients. All entries,
including those modelling a private empty state, are bilinear. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Substitute
open Matrix Finset Elim

section
variable {F Y X : Type} [Field F] {I : Type*}
  {a b d m n t : ℕ} {o : Mem ℕ} {Z : Grid F}

def flipGrid (a b : ℕ) (E : Grid F) := rectangle b a fun i j => E j i

@[simp] theorem flipGrid_eq (a b : ℕ) (E : Grid F) :
    block b a (flipGrid a b E) = (block a b E)ᵀ := by
  unfold flipGrid
  rw [block_rect]
  rfl

def collapse (a b n : ℕ) (q : Mem ℕ) (E : Grid F) (v : Picks F Y) :=
  flipGrid a n (gather a b 0 q E v)

theorem collapse_eq (a b n : ℕ) (q : Mem ℕ) (E : Grid F) (v : Picks F Y) :
    block n a (collapse a b n q E v) = (block a b E * weights b n 0 q v)ᵀ := by
  rw [collapse,flipGrid_eq]
  congr 1
  ext i j
  have e := collect_eq q v (E i.val) b 0 j.val
  rw [zero_add] at e
  change gather a b 0 q E v i.val j.val = _
  simp only [gather,tab,ite_eq_left i.isLt,e,Matrix.mul_apply,block,weights,of_apply,zero_add]
  exact (Fin.sum_univ_eq_sum_range (fun k => E i.val k *
    (if q k = j.val then (v j.val).1 k else 0)) b).symm

def table (n a b : ℕ) (o q : Mem ℕ) (E : Grid F) (u : Picks F X) (v : Picks F Y) :=
  (weights a n 0 o u)ᵀ * block a b E * weights b n 0 q v

theorem row_eq (n a b : ℕ) (o q : Mem ℕ) (E : Grid F) (u : Picks F X) (v : Picks F Y) :
    before a n 0 o (collapse a b n q E v) u = (table n a b o q E u v)ᵀ := by
  unfold before table
  rw [collapse_eq,Matrix.mul_assoc,transpose_mul (weights a n 0 o u)ᵀ,transpose_transpose]

theorem col_eq (n a b : ℕ) (o q : Mem ℕ) (E : Grid F) (u : Picks F X) (v : Picks F Y) :
    before b n 0 q (collapse b a n o (flipGrid a b E) u) v = table n a b o q E u v := by
  unfold before table
  rw [collapse_eq,flipGrid_eq,transpose_mul,transpose_transpose]

def init (w : Mem F) : Picks F Bool := fun _ => (w,false)

variable {U V : Type} [DecidableEq F]
namespace Batch
variable (L : Batch F X U I) (R : Batch F Y V I) (E : I → Grid F)

def rowTest (i : I) :=
  collapse (L.t i) (R.t i) (L.length i) (R.o i) (E i) (init (R.initial i))

def rows := L.output (L.rowTest R E)

def colTest (i : I) :=
  collapse (R.t i) (L.t i) (R.length i) (L.o i) (flipGrid (L.t i) (R.t i) (E i))
    (L.rows R E i)

def both (i : I) := (L.rows R E i,R.output (L.colTest R E) i)

structure Criteria (L : Batch F X U I) (R : Batch F Y V I) (E : I → Grid F)
    (s : ℝ) (P : I → ℕ → Pick F U → Prop) (Q : I → ℕ → Pick F V → Prop) : Prop where
  l : Dense F s L.length L.t
  r : Dense F s R.length R.t
  dim : ∀ i, R.length i = L.length i
  validL : ∀ i k, k<L.t i → L.o i k<L.length i
  validR : ∀ i k, k<R.t i → R.o i k<R.length i
  start : ∀ i, IsUnit (table (L.length i) (L.t i) (R.t i) (L.o i) (R.o i) (E i)
    (init (L.initial i)) (init (R.initial i)))
  passL : ∀ i j, j<L.length i → Pass (L.t i) (L.o i) (L.initial i) (L.localFn i) (P i) j
  passR : ∀ i j, j<R.length i → Pass (R.t i) (R.o i) (R.initial i) (R.localFn i) (Q i) j

end Batch

end

/-! The first pass produces the actual basis for the second pass.
Payloads returned on the two sides jointly preserve a regular square
matrix, in all characteristics. -/
section
variable {F Y X : Type} [Field F] {I : Type*}
  [DecidableEq F]

section
variable {U V : Type}
namespace Batch
variable {L : Batch F X U I} {R : Batch F Y V I} {E : I → Grid F} {s : ℝ}
  {P : I → ℕ → Pick F U → Prop} {Q : I → ℕ → Pick F V → Prop}
namespace Criteria
variable (h : L.Criteria R E s P Q)

include h

theorem readyL : L.Ready (L.rowTest R E) s := by
  refine ⟨h.l,h.validL,fun i => ?_⟩
  change IsUnit (before (L.t i) (L.length i) 0 (L.o i)
    (collapse (L.t i) (R.t i) (L.length i) (R.o i) (E i) (init (R.initial i)))
      (init (L.initial i)))
  rw [row_eq,Matrix.isUnit_transpose]
  exact h.start i

theorem row (i : I) :
    IsUnit (table (L.length i) (L.t i) (R.t i) (L.o i) (R.o i) (E i)
      (L.rows R E i) (init (R.initial i))) ∧ ∀ j<L.length i, P i j (L.rows R E i j) := by
  have a := choose_ok L.zero (L.localFn i) (P i)
    (h.validL i) (h.readyL.unit i) (h.passL i)
  change IsUnit (before _ _ _ _ (collapse _ _ _ _ _ _) (L.rows R E i)) ∧ _ at a
  rw [row_eq,Matrix.isUnit_transpose] at a
  exact a

theorem readyR : R.Ready (L.colTest R E) s := by
  refine ⟨h.r,h.validR,fun i => ?_⟩
  change IsUnit (before (R.t i) (R.length i) 0 (R.o i)
    (collapse (R.t i) (L.t i) (R.length i) (L.o i)
      (flipGrid (L.t i) (R.t i) (E i)) (L.rows R E i))
    (init (R.initial i)))
  rw [col_eq,h.dim]
  exact (h.row i).1

theorem correct (i : I) :
    let y := L.both R E i
    IsUnit (table (L.length i) (L.t i) (R.t i) (L.o i) (R.o i) (E i) y.1 y.2) ∧
    (∀ j<L.length i, P i j (y.1 j)) ∧ (∀ j<R.length i, Q i j (y.2 j)) := by
  have a := choose_ok R.zero (R.localFn i) (Q i)
    (h.validR i) (h.readyR.unit i) (h.passR i)
  have b := a.1
  change IsUnit (before (R.t i) (R.length i) 0 (R.o i)
    (collapse (R.t i) (L.t i) (R.length i) (L.o i)
      (flipGrid (L.t i) (R.t i) (E i)) (L.rows R E i))
    (L.both R E i).2) at b
  rw [col_eq,h.dim] at b
  exact ⟨b,(h.row i).2,a.2⟩

end Criteria
end Batch
end

/-! Coordinate tables on both sides are formed by scalar reads
and accumulators. Reading all pairs of candidate coordinates takes the
product of their counts. -/
section

theorem paid_flip {a b : I → ℕ} {E : I → Grid F} {x : I → X} {T : I → ℝ}
    (h : Budget T) (w : ∀ i, (a i:ℝ) ≤ T i ∧ (b i:ℝ) ≤ T i ∧ (a i:ℝ)*b i ≤ T i)
    (l : Paid F x a T) (r : Paid F x b T) (e : Paid F x E T) :
    Paid F x (fun i => flipGrid (a i) (b i) (E i)) T := by
  have u := Fixed.var (F:=F) (X:=ℕ × ℕ × Grid F)
  have v := Fixed.var (F:=F) (X:=((ℕ × ℕ × Grid F) × ℕ) × ℕ)
  exact (l.pair (r.pair e)).seq (u.snd.fst.payRect u.fst
    ((v.fst.fst.snd.snd.get v.snd).get v.fst.snd) _ h
    (fun i => ⟨(w i).2.1,(w i).1,by rw [mul_comm];exact (w i).2.2⟩))

theorem paid_collapse {a b n : I → ℕ} {E : I → Grid F} {x : I → X} {T : I → ℝ}
    {q : I → Mem ℕ} {v : I → Picks F Y}
    (h : Budget T) (w : ∀ i, (a i:ℝ) ≤ T i ∧ (b i:ℝ) ≤ T i ∧ (a i:ℝ)*b i ≤ T i)
    (p : ∀ i, 0 < b i) (u : ∀ i, n i ≤ b i)
    (l : Paid F x a T) (r : Paid F x b T) (d : Paid F x n T) (o : Paid F x q T)
    (e : Paid F x E T) (y : Paid F x v T) :
    Paid F x (fun i => collapse (a i) (b i) (n i) (q i) (E i) (v i)) T := by
  have g := paid_accumulate h (Budget.of_nat p) (fun i => (w i).2.2) l r
    ((Fixed.num 0).paid _ h) o e y
  exact paid_flip h (fun i => ⟨(w i).1,(Nat.cast_le.mpr (u i)).trans (w i).2.1,
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (u i)) (by positivity)).trans (w i).2.2⟩) l d g

namespace Batch
variable {U V : Type}

abbrev Side (F X : Type) := ℕ × Mem ℕ × X × Mem F
abbrev Joint (F X Y : Type) := ℕ × Grid F × Side F X × Side F Y

def side (A : Batch F X U I) (i : I) : Side F X :=
  (A.t i,A.o i,A.raw i,A.initial i)

def joint (L : Batch F X U I) (R : Batch F Y V I) (E : I → Grid F) (i : I) : Joint F X Y :=
  (L.length i,E i,L.side i,R.side i)

def bothTime (L : Batch F X U I) (R : Batch F Y V I) (s : ℝ) (i : I) :=
  (L.t i:ℝ)*R.t i + L.work s i + R.work s i

end Batch

end

/-! The two-sided P.6 program and its operation count. The two passes
can carry different payloads and use different local routines. -/
section
variable {U V : Type}
namespace Batch
variable {L : Batch F X U I} {R : Batch F Y V I} {E : I → Grid F} {s : ℝ}
  {P : I → ℕ → Pick F U → Prop} {Q : I → ℕ → Pick F V → Prop}
namespace Criteria
variable (h : L.Criteria R E s P Q)

include h

theorem limits (i : I) :
    let T := L.bothTime R s i
    1 ≤ T ∧ L.work s i ≤ T ∧ R.work s i ≤ T ∧
    (L.t i:ℝ) ≤ T ∧ (R.t i:ℝ) ≤ T ∧ (L.t i:ℝ)*R.t i ≤ T := by
  have l := (h.l.limit i).trans (Ready.dense_le i)
  have r := (h.r.limit i).trans (Ready.dense_le i)
  have c : (L.t i:ℝ) ≤ L.work s i :=
    (WideChoice.panel (h.l.pos i) (h.l.box i) h.l.gt.le).2.1.trans (Ready.dense_le i)
  have d : (R.t i:ℝ) ≤ R.work s i :=
    (WideChoice.panel (h.r.pos i) (h.r.box i) h.r.gt.le).2.1.trans (Ready.dense_le i)
  have u : 0 ≤ (L.t i:ℝ)*R.t i := by positivity
  unfold bothTime
  dsimp only
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩

theorem paid (zl : Fixed F (fun _ : X => L.zero)) (zr : Fixed F (fun _ : Y => R.zero))
    (c : L.Calls) (d : R.Calls) :
    Paid F (L.joint R E) (L.both R E) (L.bothTime R s) := by
  have u := Paid.input (F:=F) (a:=L.joint R E) (T:=L.bothTime R s)
  have n := u.fst
  have l := u.snd.snd.fst
  have r := u.snd.snd.snd
  have a := u.snd.fst
  have b : Budget (L.bothTime R s) := fun i => (h.limits i).1
  have w := fun i => (h.limits i).2.2.2
  have col := r.snd.snd.snd.thenFixed (Fixed.var.pair (Fixed.bit false)).empty b
  have p := paid_collapse b w (fun i => (h.r.pos i).trans_le (h.r.box i))
    (fun i => (h.dim i).symm.le.trans (h.r.box i)) l.fst r.fst n r.snd.fst a col
  have xx := (n.pair (l.fst.pair (l.snd.fst.pair (l.snd.snd.fst.pair
    (p.pair l.snd.snd.snd))))).seq
    ((h.readyL.paid zl c).mono (fun i => (h.limits i).2.1))
  -- Share the already substituted rows across the second pass and the return.
  let stage := fun i => (L.joint R E i,L.rows R E i)
  have carry : Paid F (L.joint R E) stage (L.bothTime R s) := u.pair xx
  apply carry.seq
  have k := Paid.input (F:=F) (a:=stage) (T:=L.bothTime R s)
  have l := k.fst.snd.snd.fst
  have r := k.fst.snd.snd.snd
  have m : Paid F stage R.length (L.bothTime R s) :=
    k.fst.fst.congr (fun i => (h.dim i).symm)
  have g := paid_flip b w l.fst r.fst k.fst.snd.fst
  have q := paid_collapse b (fun i => ⟨(w i).2.1,(w i).1,by
    rw [mul_comm]; exact (w i).2.2⟩) (fun i => (h.l.pos i).trans_le (h.l.box i))
    (fun i => (h.dim i).le.trans (h.l.box i)) r.fst l.fst m l.snd.fst g k.snd
  exact k.snd.pair ((m.pair (r.fst.pair (r.snd.fst.pair (r.snd.snd.fst.pair
    (q.pair r.snd.snd.snd))))).seq
    ((h.readyR.paid zr d).mono (fun i => (h.limits i).2.2.1)))

end Criteria
end Batch
end

end

end NR53.Substitute
