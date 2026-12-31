import Rank2.Forest.PrimalMinor
import Rank2.Internal.Product

/-! One last evaluation on the entire pencil, using two rectangular
products and one elimination. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Primal
open Matrix Run Code Pencil Elim Internal

variable {n p m r w t N C G b : ℕ} {K : Type} [Field K] [DecidableEq K]
    {a : Data n p m K} {s : Support m} {x : Fin m → K} {g : Gauge K}

structure Tools (n p m : ℕ) where
  scale : MM.Product (Fin n) (Line m) (Line m)
  mul : MM.Product (Fin n) (Fin p) (Line m)
  elim : Solve (Fin n) (Fin p)

structure Ready (T : Tools n p m) (N w t C G : ℕ) : Prop where
  hn : 0 < N
  hi : Fintype.card (Fin n) ≤ N
  hj : Fintype.card (Fin p) ≤ N
  hm : Fintype.card (Line m) ≤ N
  scale : MM.Valid T.scale w C
  mul : MM.Valid T.mul w C
  elim : Gauss T.elim t (4*N) G

abbrev Task (n p m : ℕ) := Both (Data n p m) (Named m)

variable {T : Tools n p m}

def trace (n p m : ℕ) : Code (Task n p m) (Mat (Line m) (Line m)) :=
  .matrix fun i j => if i = j then .atIdx (.seq .snd .snd) i.1 else .lit false

def form (T : Tools n p m) : Code (Task n p m) (Rect n p) :=
  let e := (.seq .fst stack : Code (Task n p m) (Big n p m))
  let l := .call T.scale (.seq (.seq e .snd) .fst) (trace n p m)
  .call Cost.plusM (.seq e .fst) (.call T.mul l (.seq (.seq e .snd) .snd))

def finalize (T : Tools n p m) : Code (Task n p m) (Tuple n p m) :=
  ((form T).seq (T.elim.seq (mark n p))).keep
    (.pair (.pair (.seq .snd .fst)
      (.pair (.seq .fst (.seq .snd .fst)) (.seq .snd .snd))) (.seq .fst (.seq .snd .snd)))

def formH (N C b : ℕ) := b + prodH N C (prodH N C b (b+2)) b + 3
def finalH (N C G b : ℕ) :=
  formH N C b + limit (4*N) (formH N C b) G
def finalW (N w t : ℕ) := 150*(N*N)+2*w+t

theorem trace_ok (hx : Stage.Bounded g b x) (hT : Ready T N w t C G)
    (a : Data n p m K) (s : Support m) :
    Cost g (trace n p m) (a,s,x) (scales x) (13*(N*N)) (b+2) := by
  refine Cost.weaken (Cost.matrix (w := 2) fun i j => ?_)
    (Code.area hT.hn hT.hm hT.hm (by decide)) le_rfl
  by_cases he : i = j
  · subst j
    simp only [ite_true,scales,Matrix.diagonal_apply_eq]
    exact ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,(hx _).trans (by omega)⟩
  · simp only [ite_eq_right he,scales,Matrix.diagonal_apply_ne _ he]
    exact (Cost.lit _ _ false).weaken (by decide) (by omega)

theorem form_ok (ha : InputBound g b a) (hx : Stage.Bounded g b x)
    (hT : Ready T N w t C G) (s : Support m) :
    Cost g (form T) (a,s,x) (atPoint a (Support.all m) x) (104*(N*N)+2*w)
      (formH N C b) := by
  have he : Cost g (.seq .fst stack : Code (Task n p m) (Big n p m))
      (a,s,x) (base a,u a,v a) (26*(N*N)) b := by
    have ht : Meets ((.fst : Code (Task n p m) (Data n p m)).run (height g) (a,s,x)) a 0 0 :=
      ⟨rfl,le_rfl,le_rfl⟩
    have hs := stack_meets g a hT.hn (by simpa using hT.hi) (by simpa using hT.hj)
      (by simpa using hT.hm)
    exact ⟨(seq_meets ht hs).weaken (by omega) (by omega),ha.1,ha.2.1,ha.2.2⟩
  have hl := he.right.left.matMul (trace_ok hx hT a s) hT.scale hT.hi hT.hm hT.hm
  have hr := hl.matMul he.right.right hT.mul hT.hi hT.hm hT.hj
  rw [atPoint_formula]
  refine (he.left.matAdd hr).weaken ?_ le_rfl
  have hp : Cost.plusW (Fin n) (Fin p) ≤ 13*(N*N) :=
    Code.area hT.hn hT.hi hT.hj (by decide)
  omega

theorem finalize_ok {full : Bool} (ha : InputBound g b a) (hx : Stage.Bounded g b x)
    (hT : Ready T N w t C G) (hs : Selected full a s x) :
    ∃ y : Report n p m, Meets ((finalize T).run (height g) (a,s,x)) (y,x)
      (finalW N w t) (finalH N C G b) ∧ Realization full a y x := by
  have hA := form_ok ha hx hT s
  obtain ⟨r,P,he,hP⟩ := hT.elim K g _ (atPoint a (Support.all m) x) hA.low
  obtain ⟨I,J,hm,hr⟩ := mark_ok g hs hP
  have hw := seq_meets hA.run (seq_meets he hm)
  have hv : Meets ((.pair (.pair (.seq .snd .fst)
      (.pair (.seq .fst (.seq .snd .fst)) (.seq .snd .snd))) (.seq .fst (.seq .snd .snd)) :
      Code (Both (Task n p m) (Label n p)) (Tuple n p m)).run (height g)
      ((a,s,x),r,I,J)) ((r,s,I,J),x) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  refine ⟨_,(keep_meets hw hv).weaken ?_ ?_,hr⟩
  · have hi : n ≤ N := by simpa using hT.hi
    have hj : p ≤ N := by simpa using hT.hj
    have h₁ := Nat.mul_le_mul hi (Nat.add_le_add_right (Nat.mul_le_mul_right 6 hj) 3)
    have h₂ := Nat.mul_le_mul hj (Nat.add_le_add_right (Nat.mul_le_mul_right 6 hi) 3)
    unfold finalW markW
    nlinarith only [h₁,h₂,Nat.le_mul_of_pos_left N hT.hn]
  · unfold finalH; omega

end Rank2.Primal

