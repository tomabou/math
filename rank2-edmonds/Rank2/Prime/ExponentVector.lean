import Rank2.Prime.ExponentCall

/-! Joint work, answer and height guarantees for the decoding pass. An empty input
requires only an integer table of zero exponents. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Exponent
open Pencil Code Run Polynomial

variable {n p m k r b w : ℕ} {K : Type} [Field K] [DecidableEq K]
    {a : Data n p m K} {g : Gauge K} {y : Primal.Report n p m} {s t : Support m}
    {q : Solver (side n m) (side p m) m} {u : Primal.Proc n p m k}
    {h b₁ b₂ w₁ w₂ : ℕ}
    {P Q : ℕ[X]} {f : Decode n p m}

def Correct (f : Decode n p m) (w : ℕ) (Q : ℕ[X]) : Prop :=
  (∀ (K : Type) [Field K] [DecidableEq K] {a : Data n p m K}
    {y : Primal.Report n p m}, Primal.Recorded a y →
      ∃ h, Finishes a y (f.run (fun _ => 0) (a,y)) w h) ∧
  ∀ {a : Data n p m ℚ} {y : Primal.Report n p m}, Primal.Recorded a y →
    Finishes a y (f.run bits (a,y)) w (Q.eval (inputLength a))

theorem again_correct (hq : Assembly.Works true q w P)
    (hb : ∀ (a : Data n p m ℚ) (y : Primal.Report n p m),
      inputLength a + 5 + P.eval (inputLength (input a y)) ≤ Q.eval (inputLength a)) :
    Correct (again q) (againW n p m w) Q := by
  constructor
  · intro K _ _ a y hy
    have ha : InputBound none 0 a :=
      ⟨fun _ _ => le_rfl,fun _ _ => le_rfl,fun _ _ => le_rfl⟩
    obtain ⟨_,hw,ho⟩ := hq.1 K (input a y)
    exact ⟨_,again_ok ha hy (ho rfl).1 hw le_rfl⟩
  · intro a y hy
    obtain ⟨_,hw,hb',ho⟩ := hq.2 (input a y)
    obtain ⟨d,hd,hw'⟩ := again_ok (q := q) (input_small a) hy (ho rfl).1 hw hb'
    exact ⟨d,hd,hw'.weaken le_rfl (hb a y)⟩

theorem zeros_correct (h : ¬(0 < n ∧ 0 < p)) (Q : ℕ[X]) :
    Correct (zeros n p m) (m*3) Q := by
  constructor
  · intro K _ _ a y hy
    exact ⟨_,zeros_ok none hy h⟩
  · intro a y hy
    obtain ⟨d,hd,hw⟩ := zeros_ok rational hy h
    exact ⟨d,hd,hw.weaken le_rfl (Nat.zero_le _)⟩

theorem vector (P : ℕ[X]) : ∃ Q : ℕ[X], ∀ {n p m w : ℕ}
    {q : Solver (side n m) (side p m) m}, Assembly.Works true q w P →
    ∃ f : Decode n p m, Correct f (againW n p m w) Q := by
  obtain ⟨Q,hQ⟩ := polynomial 0 P
  refine ⟨Q,?_⟩
  intro n p m w q hq
  by_cases h : 0 < n ∧ 0 < p
  · refine ⟨_,again_correct hq (fun a y => ?_)⟩
    simpa only [eval_zero,zero_add] using hQ h.1 h.2 a y
  · have hw : m*3 ≤ againW n p m w := by unfold againW; omega
    have hs := zeros_correct (m := m) h Q
    refine ⟨zeros n p m,?_⟩
    constructor
    · intro K _ _ a y hy
      obtain ⟨k,d,hd,ht⟩ := hs.1 K hy
      exact ⟨k,d,hd,ht.weaken hw le_rfl⟩
    · intro a y hy
      obtain ⟨d,hd,ht⟩ := hs.2 hy
      exact ⟨d,hd,ht.weaken hw le_rfl⟩

end Rank2.Exponent

