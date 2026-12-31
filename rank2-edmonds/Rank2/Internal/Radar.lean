import Rank2.Internal.PlanRead

/-! A batch of constant-degree one-variable probes. Two raw
determinants enforce simultaneous regularity, and a third test
requires a genuine change of the pivot coordinate. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star.Radar
open Transfer Pencil
open Bridge (spike)

abbrev Raw := Both Scalar (Both Scalar Duo)
abbrev R := PowerF Raw
abbrev Sample (m : ℕ) := (Query m × Flash.Mark) ⊕ Option Bool

def degree := Flash.limit + 2
def size (m : ℕ) := Online.Numbered.size (Sample m)

def delta : R := .sub .variableX (.fixed .fst)
def change (b : Bool) : R :=
  if b then .mul (.fixed (.seq .snd .fst)) delta else delta

def main (b : Bool) : SquareF.Form Raw :=
  let p : Code Raw Duo := .seq .snd .snd
  let a : Code Raw Box := if b then p.seq .fst else p.seq .snd
  fun i j => .sub (SquareF.unit _ i j) (.mul (change b) (.fixed (.get a i j)))

def raw : Option Bool → R
  | none => delta
  | some b => SquareF.det (main b)

variable {m n w h : ℕ} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
    {X : Raw K} {A C S : Mid m K} {u t c : K}
    {i j p q k l r : Fin m} {T : Ticket m} {f : Parents m}

theorem bound_raw (i : Option Bool) : (raw i).bound < degree+1 := by
  have hd : (raw i).bound ≤ 2 := by rcases i with _|(_|_) <;> decide
  exact hd.trans_lt (by unfold degree; omega)

theorem bound_mark (i : Flash.Mark) : (Flash.mark i).bound < degree+1 :=
  (Flash.bound i).trans_lt (by unfold degree; omega)

def read (A C : Mid m K) (r : Fin m) (u c : K) : Raw K :=
  (u,c,block A r r,block C r r)

theorem ev_delta (A C : Mid m K) (r : Fin m) (u c t : K) :
    delta.atValue (read A C r u c) t = t-u := by
  rw [delta,PowerF.at_sub,PowerF.at_variable,PowerF.at_fixed]; rfl

theorem ev_main (A C : Mid m K) (r : Fin m) (u c t : K) (b : Bool) :
    SquareF.ev (main b) (read A C r u c) t =
      if b then 1-block A r r * Site.probe (c*(t-u))
      else 1-block C r r * Site.probe (t-u) := by
  ext i j
  cases b <;> simp only [main,change,Bool.false_eq_true,ite_false,ite_true,Site.probe,
    Matrix.mul_smul,Matrix.mul_one,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
    ← SquareF.ev_cell,PowerF.at_sub,PowerF.at_mul,PowerF.at_fixed,ev_delta]
  all_goals simp only [SquareF.ev_cell,SquareF.ev_unit]; rfl

theorem ev_raw (A C : Mid m K) (r : Fin m) (u c t : K) (b : Bool) :
    (raw (some b)).atValue (read A C r u c) t ≠ 0 ↔
      if b then regular A (scales (spike r (c*(t-u))))
      else regular C (scales (spike r (t-u))) := by
  rw [raw,SquareF.ev_det,ev_main]
  cases b <;> simp only [Bool.false_eq_true,ite_true,ite_false] <;>
    rw [Site.regular_iff,regular,Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]

def flashCoeffs (H : Flash.Data K) (i : Flash.Mark) : Fin (degree+1) → K :=
  val ((Flash.mark i).vector (degree+1)) H

def rawCoeffs (H : Raw K) (i : Option Bool) : Fin (degree+1) → K :=
  val ((raw i).vector (degree+1)) H

def tests (A C : Mid m K) (k r : Fin m) (u c : K) (T : Ticket m) (f : Parents m) :
    Sample m → Fin (degree+1) → K
  | .inl (d,i) => flashCoeffs (chart A k (Plan.five T f k r d) u c) i
  | .inr i => rawCoeffs (read A C r u c) i

def Passed (A C : Mid m K) (k r : Fin m) (u c : K) (T : Ticket m) (f : Parents m)
    (t : K) :=
  ∀ i, (∃ x, Fast.value (tests A C k r u c T f i) x ≠ 0) →
    Fast.value (tests A C k r u c T f i) t ≠ 0

namespace Passed

theorem direct (h : Passed A C k r u c T f t) (i : Option Bool) {x : K}
    (hx : (raw i).atValue (read A C r u c) x ≠ 0) :
    (raw i).atValue (read A C r u c) t ≠ 0 := by
  have he := h (.inr i)
  simp only [tests,rawCoeffs,PowerF.vector_ok _ (bound_raw _)] at he
  exact he ⟨x,hx⟩

theorem change (h : Passed A C k r u c T f t) : t-u ≠ 0 := by
  have he := h.direct none (x := u+1)
  simpa only [raw,ev_delta,add_sub_cancel_left,ne_eq,one_ne_zero,not_false_eq_true,
    true_implies] using he

theorem valid (h : Passed A C k r u c T f t) :
    regular A (scales (spike r (c*(t-u)))) ∧ regular C (scales (spike r (t-u))) := by
  have he (b : Bool) := h.direct (some b) (x := u)
  simp only [ev_raw,sub_self,mul_zero] at he
  have hz (D : Mid m K) : regular D (scales (spike r 0)) := by
    rw [Site.regular_iff]; simp [regular,Site.probe]
  exact ⟨he true (hz A),he false (hz C)⟩

theorem saved (h : Passed A C k r u c T f t) (d : Query m) :
    Saved A k (Plan.five T f k r d) u c t := by
  intro i hi
  have he := h (.inl (d,i))
  simp only [tests,flashCoeffs,PowerF.vector_ok _ (bound_mark _)] at he
  exact he ⟨u,hi⟩

end Passed
end Rank2.Internal.Star.Radar
