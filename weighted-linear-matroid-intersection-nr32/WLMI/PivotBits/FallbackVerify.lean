import WLMI.PivotBits.FallbackCert
import WLMI.PivotBits.Actual
import WLMI.Pairs.OfferCost

/-!
# Refreshing arbitrary proposals in the original field

The proposed labels may be incomplete or repeated and no invertibility
hypothesis is imposed. We use the actual padded elimination command.
-/
noncomputable section
namespace WLMI.PivotBits.Solver
open WLMI.Model WLMI.Height
variable {K : Type} [Field K] {r n b L v : ℕ} {g : Gauge K}
    {A : Tab K r n}

theorem dress (h : Table g (Matrix.of A) b) (a : Lab r n) :
    Table g (Fast.dress A a) b := by
  obtain ⟨d,hd,hb,h⟩ := h
  refine ⟨d,hd,hb,?_⟩
  intro i j
  rw [Fast.dress]
  cases a j with
  | some e => exact h i e
  | none =>
    change g.short b (d * (if i = j then 1 else 0))
    split
    · rw [mul_one]; exact hb
    · rw [mul_zero]; exact g.zero _

/-- All field expressions used in the zero tests and identity-column tests. -/
inductive Tests (A : Tab K r n) : K → Prop
  | zero : Tests A 0
  | one : Tests A 1
  | read (i e) : Tests A (A i e)
  | diff (i j e) : Tests A (A j e - if j = i then 1 else 0)

theorem tests (h : Table g (Matrix.of A) b) : Joint g (Tests A) (b+1) := by
  obtain ⟨d,hd,hb,h⟩ := h
  refine ⟨d,hd,g.mono (Nat.le_succ b) hb,?_⟩
  intro x hx
  cases hx with
  | zero => rw [mul_zero]; exact g.zero _
  | one => rw [mul_one]; exact g.mono (Nat.le_succ b) hb
  | read i e => exact g.mono (Nat.le_succ b) (h i e)
  | diff i j e =>
    rw [mul_sub,sub_eq_add_neg]
    apply g.plus (h j e)
    apply g.neg
    split
    · rw [mul_one]; exact hb
    · rw [mul_zero]; exact g.zero _

variable [DecidableEq K]
    (P : Gauss.Scheme K (2*r) L) (hr : 0 < r) (R : MM.Product K r n r v)

def reviewBound (g : Gauge K) (r b : ℕ) := budget g (4*r) b+b+g.loss+r

/-- The three field-valued commands used by the actual verifier. -/
def Audit (P : Gauss.Scheme K (2*r) L) (hr : 0 < r) (R : MM.Product K r n r v)
    (g : Gauge K) (A : Tab K r n) (a : Lab r n) (b : ℕ) :=
  let E := Gauss.eliminate P hr le_rfl le_rfl
  let X := result Fast.dressCode (A,a)
  let Y := result E.code X
  let Z := result R (Y,A)
  Table g X b ∧ Table g Y (budget g (4*r) b) ∧
  Table g (Matrix.of Z) (reviewBound g r b) ∧
  result (Fast.refreshCode E R) (A,a) = (Z,a)

theorem audit (ha : Table g (Matrix.of A) b) (a : Lab r n) : Audit P hr R g A a b := by
  simp only [Audit,result_eq]
  have hx := dress ha a
  have hy := eliminate_bound P hr le_rfl le_rfl hx
  exact ⟨hx,hy,mm hy ha,rfl⟩

theorem refresh (ha : Table g (Matrix.of A) b) (a : Lab r n) :
    Table g (Matrix.of (Fast.refresh (Gauss.eliminate P hr le_rfl le_rfl) A a).1)
      (reviewBound g r b) :=
  mm (eliminate_bound P hr le_rfl le_rfl (dress ha a)) ha

def Review (P : Gauss.Scheme K (2*r) L) (hr : 0 < r) (R : MM.Product K r n r v)
    (g : Gauge K) (p : Input K r n) (ε : ℝ) (q : Offer.Witness r n) (b : ℕ) :=
  let E := Gauss.eliminate P hr le_rfl le_rfl
  let S := Offer.refresh E p.1 p.2.1 q.1
  let ans := result (Offer.acceptsCode E R) (p,ε,q)
  Audit P hr R g p.1 q.1.1 b ∧ Audit P hr R g p.2.1 q.1.2 b ∧
  Tables g S (reviewBound g r b) ∧
  Joint g (Tests S.1.1) (reviewBound g r b+1) ∧
  Joint g (Tests S.2.1) (reviewBound g r b+1) ∧
  ans = result Offer.pretestCode (S,p.2.2,ε,q.2) ∧
  (ans = true ↔ Offer.Credible p.1 p.2.1 p.2.2 ε S q.2)

theorem review (p : Input K r n) (ε : ℝ) (q : Offer.Witness r n)
    (hd : Table g (Matrix.of p.1) b) (hf : Table g (Matrix.of p.2.1) b) :
    Review P hr R g p ε q b := by
  refine ⟨audit P hr R hd _,audit P hr R hf _,
    ⟨refresh P hr hd _,refresh P hr hf _⟩,
    tests (refresh P hr hd _),tests (refresh P hr hf _),?_,?_⟩
  · rw [result_eq,result_eq]
    rfl
  · rw [result_eq]
    exact Offer.accepts_iff _

end WLMI.PivotBits.Solver
