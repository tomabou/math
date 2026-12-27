import WLMI.History.Field
import WLMI.WeightBits.SetupBits

/-!
# Reducing bit control to the nonlinear instructions

These observables are used only for analysis. They do not modify the
machine, choose a program or inspect the magnitude of any live value.
For a product only the smaller of the two operands is measured.
-/
noncomputable section
namespace WLMI.History
open Twin WeightBits

variable {k m d b : ℕ} {x : V} {a : Instruction}

def magnitude (q : ℚ) := max q.num.natAbs q.den

theorem magnitude_le {q : ℚ} : magnitude q ≤ 2^k ↔ WeightBits.Height q k := max_le_iff

def costReal (r : ℝ) : ℕ := by
  classical
  exact if h : ∃ q : ℚ, r = (q : ℝ) then magnitude h.choose else 0

@[simp] theorem costReal_cast (q : ℚ) : costReal (q : ℝ) = magnitude q := by
  have h : ∃ t : ℚ, (q : ℝ) = t := ⟨q,rfl⟩
  rw [costReal,dite_eq_left h,← Rat.cast_injective (α:=ℝ) h.choose_spec]

theorem real_bound {r : ℝ} (hr : RealAt d b r) (h : costReal r ≤ 2^k) : RealHeight r k := by
  obtain ⟨q,rfl,_⟩ := hr
  rw [costReal_cast] at h
  exact ⟨q,rfl,magnitude_le.mp h⟩

def charge (a : Instruction) (x : V) : ℕ :=
  match a with
  | .kmul => min (magnitude x.fst.scalar) (magnitude x.snd.scalar)
  | .kinv => magnitude x.scalar
  | .rtimes => min (costReal x.fst.weight) (costReal x.snd.weight)
  | .rinv => costReal x.weight
  | .nmul => min x.fst.natural x.snd.natural
  | _ => 0

def operand (e : Event) : ℕ := max (opPeak e.1) (charge e.1 e.2)

theorem field_local (h : operand (a,x) ≤ 2^k) : Local k a x := by
  have hc : charge a x ≤ 2^k := (max_le_iff.mp h).2
  cases a <;> simp only [Local,charge,min_le_iff,magnitude_le] at hc ⊢ <;>
    first | exact True.intro | exact hc

theorem weight_safe (hx : Covered d b x) (h : operand (a,x) ≤ 2^k) : Safe k a x := by
  have hc : charge a x ≤ 2^k := (max_le_iff.mp h).2
  refine ⟨atom_static (a:=a) (max_le_iff.mp h).1,?_⟩
  cases a <;> simp only [Guard,charge,min_le_iff] at hc ⊢ <;> try exact True.intro
  case nmul => exact hc
  case rtimes =>
    exact hc.imp (real_bound hx.fst.weight) (real_bound hx.snd.weight)
  case rinv => exact real_bound hx.weight hc

/-- The precondition for this policy is purely numerical. Rationality of
the real registers follows inductively, even for an arbitrary finite tree. -/
def numeric (k : ℕ) : Policy (WeightBits.State k) := { policy k with
  Safe a x := operand (a,x) ≤ 2^k
  step := fun hx hs => (policy k).step hx (weight_safe hx hs) }

theorem static_of_within {σ : Type} (P : Policy σ) (hs : ∀ i, i ≤ 2^k → P.Static i)
    {c : Twin.Tree} (h : Within k c) : Static P c := by
  unfold Within at h
  induction c <;> simp only [treePeak,max_le_iff,Static] at h ⊢
  case seq _ _ ih ig | pair _ _ ih ig => exact ⟨ih h.1,ig h.2⟩
  case branch _ _ _ ih ig il | option _ _ _ ih ig il | sum _ _ _ ih ig il
     | unwind _ _ _ ih ig il => exact ⟨ih h.1,ig h.2.1,il h.2.2⟩
  case table _ _ ih | alarm _ _ ih => exact ⟨hs _ h.1,ih h.2⟩
  case stream _ _ _ ih ig | fold _ _ _ ih ig | repeatUntil _ _ _ ih ig =>
    exact ⟨hs _ h.1,ih h.2.1,ig h.2.2⟩

end WLMI.History
