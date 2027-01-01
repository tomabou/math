import WLMI.ThreadBits.LongRun
import WLMI.ThreadBits.Ordinary
import WLMI.NumberHeight.Interpreters
import WLMI.NumberHeight.Resources

/-! # A common local hypothesis retaining number and digit support -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
namespace WLMI.ThreadBits
open History Height Epilogue Skin.Final FieldHeight LV
variable {R : Resources} {f : ℕ → ℕ}

/-- Local checks with the two representation invariants of each actual interpreter. -/
def ClosedChecks (R : Resources) (f : ℕ → ℕ) : Prop :=
  ∀ {r n} (_ : Domain r n) (_ : Thick r n) {K : Type} [Field K] [DecidableEq K]
    (C : Machine K), Indexing.Numbers C → ∀ (k : ℕ), Digits.Machinery C R.q k →
    ∀ (O : Origin K (width R.N n) (rank r)), Roots C O k → r ≤ k →
      Dummy.size r n ≤ k → Flag.Distinct O.s →
      LongTerms C O R.f R.w R.m R.q R.D (f k) k (Setup.stock R n)

/-- The same invariants at a timed call, after solving the recursive equations. -/
def ClosedBound (R : Resources) (M e : ℕ) : Prop :=
  ∀ {r n} (h : Domain r n) (hg : Thick r n) {K : Type} [Field K] [DecidableEq K]
    (C : Machine K), Indexing.Numbers C →
    ∀ (s : Flag.Alphabet K (width R.N n)) (x : Input K r (Dummy.size r n))
      (k : ℕ), Digits.Machinery C R.q k →
      2 ≤ k → r ≤ k → Dummy.size r n ≤ k → width R.N n ≤ k → C.g.loss ≤ k →
      Table C.g (Matrix.of x.1) k → Table C.g (Matrix.of x.2.1) k →
      Letters C.g (Flag.letter s) k → Flag.Distinct s →
      ∀ u, Call C (M*k^e) u (Setup.book R h hg) s x

theorem ClosedChecks.bound (h : ClosedChecks R f) (hf : Poly f) :
    ∃ M e, ClosedBound R M e := by
  obtain ⟨M,e,hw⟩ := hf.sup (Start.major_poly R.q)
  refine ⟨M,e,?_⟩
  intro r n hr hg K _ _ C I s x k U hp h₁ h₂ h₃ h₄ ha hb hs hh u
  have hk := max_le_iff.mp (hw k (by omega))
  have ho : Roots C (origin (rank r) s x) k :=
    ⟨hp,h₁,h₂,Nat.mul_le_mul_left 578 h₁,h₃,h₄,ha,hb,hs⟩
  have H := h hr hg C I k U _ ho h₁ h₂ hh
  have ht := H.solve (R.rates hr) (hr.region hg R.N) h₂ (by decide : 100 ≤ 100) hr.size
  exact to_book hr hg I.laws s x (ht.check.mono hk.1) ha hb hs
    ((Start.price_le C R.q h₁ h₂ h₄).trans hk.2) u

end WLMI.ThreadBits
