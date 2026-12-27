import WLMI.ThreadBits.Origin
import WLMI.ThreadBits.Opening
import WLMI.ThreadBits.StartFee
import WLMI.ThreadBits.Candidates

/-! # The single recursive implementation behind the three alternatives -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
namespace WLMI.ThreadBits
open History Height LV Epilogue Skin.Final FieldHeight
open Twin (Joint tree)
variable {R : Resources} {r n k j l : ℕ}
  {K : Type} [Field K] [DecidableEq K] {C : Machine K}

def Recursive (R : Resources) (f : ℕ → ℕ) : Prop :=
  ∀ {r n} (h : Domain r n) (hg : Thick r n) {K : Type} [Field K] [DecidableEq K]
    (C : Machine K), Laws C → ∀ (k : ℕ) (O : Origin K (width R.N n) (rank r)),
    Roots C O k → r ≤ k → Dummy.size r n ≤ k → Flag.Distinct O.s → Wide C O (f k) (solver R h hg K)

theorem to_book (h : Domain r n) (hg : Thick r n) (L : Laws C)
    (s : Flag.Alphabet K (width R.N n)) (x : Input K r (Dummy.size r n))
    (hw : Wide C (origin (rank r) s x) j (solver R h hg K))
    (ha : Table C.g (Matrix.of x.1) k) (hb : Table C.g (Matrix.of x.2.1) k)
    (hs : Letters C.g (Flag.letter s) k)
    (hj : Start.price C R.q (Dummy.size r n) r k k ≤ j) (u : ℕ) :
    Call C j u (Setup.book R h hg) s x := by
  have hp : Joint C.link (Shape.wIn C _ _ _) (Shape.memo _) (solver R h hg K) (solver R h hg K) :=
    (R.package h hg).joint (Twin.world K) (Twin.world K) C.link
  exact JTrace.timed L
    (opening_trace L R.q h.pos (by unfold rank; omega) s x _ hp hw ha hb hs hj) u

theorem Recursive.bound {f : ℕ → ℕ} (h : Recursive R f) (hf : Poly f) :
    ∃ M e, SolverBound R M e := by
  obtain ⟨M,e,hw⟩ := hf.sup (Start.major_poly R.q)
  refine ⟨M,e,?_⟩
  intro r n hr hg K _ _ C L s x k hp h₁ h₂ h₃ h₄ ha hb hs hh u
  have hk := max_le_iff.mp (hw k (by omega))
  have ho : Roots C (origin (rank r) s x) k :=
    ⟨hp,h₁,h₂,Nat.mul_le_mul_left 578 h₁,h₃,h₄,ha,hb,hs⟩
  exact to_book hr hg L s x ((h hr hg C L k _ ho h₁ h₂ hh).mono hk.1) ha hb hs
    ((Start.price_le C R.q h₁ h₂ h₄).trans hk.2) u

theorem Recursive.polynomial {f : ℕ → ℕ} {D : ℕ} {p : Setup.Compiler}
    (h : Recursive R f) (hf : Poly f) (hr : Setup.Routed p R) (hs : Setup.SmallSetup p)
    (ht : ∀ r n (A B : Tab ℚ r n) (w : Fin n → ℚ) (ξ : Tape p r n),
      (run p (WeightBits.input A B w) ξ).2 ≤ D * max 1 n * (max 1 r)^3) :
    PolynomialBits p := by
  obtain ⟨M,e,ha⟩ := h.bound hf
  exact ha.polynomial hr hs ht

end WLMI.ThreadBits
