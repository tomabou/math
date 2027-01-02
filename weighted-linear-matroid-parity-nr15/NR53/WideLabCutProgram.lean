import NR53.WideLabSparseStep
import NR53.WideLabVisitBook

/-! D.3. A cut request first pulls back the test. Only a zero entry at the original pin issues a P.13 query. The initial empty support also passes through the forward map. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred
open Matrix Finset Module Skew Substitute Substitute.Pool
variable {F : Type} [Field F] {N m i j k : ℕ}
  {a b : Fin N} {L S : Set (Fin N)} {p s : Fin N → ℤ}
  {M : (Fin N → F) ≃ₗ[F] (Fin N → F)} {A : Form F (Fin N → F)}
  {G : Ext F (Fin N → F) ≃ₗ[F] Ext F (Fin N → F)}
  {v z : Mem F} {l : ℤ} {P : Recover.Tagged F (Fin N) (Fin m)}
open NR53.Recovery
variable [DecidableEq F] {δ : ℝ} {solver : Book.Solver F} {C : ℕ} {R : Region}

section

abbrev CutInput (F : Type) := (SparseMap F × ℕ) × Recovery.Labels.Name (Book F)

def sent (P : Recover.Tagged F (Fin N) (Fin m)) (p s : Fin N → ℤ)
    (a b : Fin N) (M : (Fin N → F) ≃ₗ[F] (Fin N → F)) (A : Form F (Fin N → F))
    (G : Ext F (Fin N → F) ≃ₗ[F] Ext F (Fin N → F)) :
    Recover.Tagged F (Fin N) (Fin m) :=
  fun J => send (P J) p s a b (bundle a b M A) G

namespace CutInput
variable (solver : Book.Solver F) (y : CutInput F)

def requires (z : Mem F) := decide (z y.1.2 = 0)
def chooseOld (z : Mem F) : Recovery.Labels.Return F :=
  if requires y z then (solver.run (y.2,z)).1 else Pool.empty F noneChosen

def transmit (r : Recovery.Labels.Return F) : Recovery.Labels.Return F :=
  (0,y.1.1.forward (store r.2.1 y.1.2 r.1),r.2.2)

def reply (z : Mem F) := transmit y (chooseOld solver y (y.1.1.back z))

def bill (δ : ℝ) (R : Region) := y.1.1.charge + R.time δ

structure Issued (y : CutInput F) (P : Recover.Tagged F (Fin N) (Fin m)) (R : Region)
    (L S : Set (Fin N)) (p s : Fin N → ℤ) (a b : Fin N) (l : ℤ)
    (M : (Fin N → F) ≃ₗ[F] (Fin N → F)) (A : Form F (Fin N → F))
    (G : Ext F (Fin N → F) ≃ₗ[F] Ext F (Fin N → F)) : Prop where
  compact : Compact L S p s a b M A G
  stored : y.1.1.Represents L S (switch a p) M
  pin : y.1.2 = a.val
  empty : P ∅ 0 0 1 1
  stars : Realizes (stretch p a l) s (Recover.forget P) (stars F a L)
  pages : ∀ (u : Mem F) w d, Recover.Query (stretch p a l) s a L w d (atN N u) →
    Book.Serves (y.2,u) R (Book.responseTo P a u)

end CutInput

end

/-! D.3. Every nonempty query is legal and its time is charged to the saved pages of that cut. -/
namespace CutInput
variable {y : CutInput F}

theorem Issued.query (r : Issued y P R L S p s a b l M A G)
    (t : band L (switch a p) (switch a s) b (atN N z))
    (u : atN N z ≠ 0) (e : y.requires (y.1.1.back z) = true) :
    Recover.Query (stretch p a l) s a L (switch a p b-l) (switch a s b)
      (atN N (y.1.1.back z)) := by
  rw [r.stored.back_eq]
  apply r.compact.query l t u
  rw [← r.stored.back_eq]
  rw [requires,r.pin] at e
  exact of_decide_eq_true e

theorem Issued.solved (r : Issued y P R L S p s a b l M A G)
    (h : Book.HandlesTime δ solver C)
    (t : band L (switch a p) (switch a s) b (atN N z))
    (u : atN N z ≠ 0) (e : y.requires (y.1.1.back z) = true) :
    let o := solver.run (y.2,y.1.1.back z)
    Book.responseTo P a (y.1.1.back z) o.1 ∧ (o.2:ℝ) ≤ C * R.time δ :=
  h _ _ _ (r.pages _ _ _ (r.query t u e))

theorem insert_clear (v : Mem F) (a : Fin N) (d : F) (t : atN N v a = 0) :
    atN N (store v a.val d) = carried a d (atN N v) := by
  ext i
  by_cases h : i = a
  · subst i;simp [carried,axis,show v a.val = 0 from t,atN]
  simp [atN,store,axis,h,show i.val ≠ a.val from fun b => h (Fin.ext b),carried]

/-! D.3. Either path gives a real mask and a nonzero ratio against the exact test received from the substitution algorithm. -/
theorem Issued.answer (r : Issued y P R L S p s a b l M A G)
    (h : Book.HandlesTime δ solver C)
    (t : band L (switch a p) (switch a s) b (atN N z))
    (u : atN N z ≠ 0) :
    let v := y.reply solver z
    v.1 = 0 ∧ band L (switch a p) (switch a s) b (atN N v.2.1) ∧
      Delivered (sent P p s a b M A G (Pool.chosen m v.2.2)) b (atN N v.2.1) ∧
      atN N z ⬝ᵥ atN N v.2.1 ≠ 0 := by
  refine ⟨rfl,?_⟩
  by_cases e : y.requires (y.1.1.back z) = true
  · have v := (r.solved h t u e).1
    have q := r.query t u e
    unfold Book.responseTo at v
    have w := v.named r.stars q
    have g := v.unit
    rw [r.stored.back_eq] at g
    have a₀ : incoming M (switch a p) (atN N z) a = 0 := by
      rw [← r.stored.back_eq]
      exact q.zero
    simp only [reply,chooseOld,ite_eq_left e,transmit,r.pin,r.stored.forward_eq,
      insert_clear _ _ _ v.clear]
    exact r.compact.picked_offer a₀ w g
  have a₀ : incoming M (switch a p) (atN N z) a ≠ 0 := by
    rw [← r.stored.back_eq]
    simpa [requires,r.pin,atN] using e
  have m₀ : atN N (store (fun _ => (0:F)) a.val 1) = axis F a := by
    have k := insert_clear (fun _ => 0) a (1:F) rfl
    rw [k,carried,one_smul,show atN N (fun _ => (0:F)) = 0 from rfl,add_zero]
  simp only [reply,chooseOld,ite_eq_right e,transmit,Pool.empty,
    r.pin,r.stored.forward_eq,m₀]
  exact r.compact.empty_offer l t (P:=P (Pool.chosen m noneChosen))
    (by rw [show Pool.chosen m noneChosen = ∅ from Pool.chosen_empty];exact r.empty) a₀

/-! D.3. The program queries the real subtree only on the tested branch. The unused response consumes no recursive time. -/
section
variable {J : Type*} {T : J → ℝ}

structure Fits (solver : Book.Solver F) (C : ℕ) (y : CutInput F) (z : Mem F) (t : ℝ) : Prop where
  sparse : y.1.1.charge ≤ t
  book : y.requires (y.1.1.back z) = true →
    ((solver.run (y.2,y.1.1.back z)).2:ℝ) ≤ C*t

theorem Issued.fits (r : Issued y P R L S p s a b l M A G)
    (h : Book.HandlesTime δ solver C) (d : 0 < δ)
    (t : band L (switch a p) (switch a s) b (atN N z))
    (u : atN N z ≠ 0) {w : ℝ} (b₀ : y.bill δ R ≤ w) :
    Fits solver C y z w := by
  refine ⟨(le_add_of_nonneg_right (zero_le_one.trans (R.time_pos d))).trans b₀,?_⟩
  intro e
  exact (r.solved h t u e).2.trans
    (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left
      (zero_le_one.trans y.1.1.one)).trans b₀) (by positivity))

theorem Fits.one {t : ℝ} (q : Fits solver C y z t) : 1 ≤ t :=
  y.1.1.one.trans q.sparse

variable (d : J → CutInput F) (u : J → Mem F)
    (f : ∀ i, Fits solver C (d i) (u i) (T i))
include f

theorem paid_choose :
    Paid F (fun i => (d i,(d i).1.1.back (u i)))
      (fun i => chooseOld solver (d i) ((d i).1.1.back (u i))) T := by
  have h : Budget T := fun i => (f i).one
  let a := fun i => (d i,(d i).1.1.back (u i))
  have v := Fixed.var (F:=F) (X:=CutInput F × Mem F)
  refine Paid.split (p:=fun i => (d i).requires (a i).2) h
    ((v.snd.get v.fst.fst.snd).isZero.paid a h) ?_ ?_
  · apply (((v.fst.snd.pair v.snd).paid a h).pull
      (fun i : {j // (d j).requires (a j).2 = true} => i.val)).seq
    refine ⟨solver,C,fun i => ⟨?_,(f i.val).book i.property⟩⟩
    exact (ite_eq_left i.property).symm
  have b := (Fixed.lit (X:=CutInput F × Mem F) (1:F)).pair ((Fixed.lit (0:F)).empty.pair (Fixed.bit false).empty)
  apply (b.paid a h |>.pull Subtype.val).congr
  intro i
  rw [chooseOld,ite_eq_right i.property];rfl

end

end CutInput

end NR53.Wedge.Spin.Deferred
