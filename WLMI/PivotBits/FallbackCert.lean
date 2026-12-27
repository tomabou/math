import WLMI.PivotBits.FallbackReach
import WLMI.Reduction.Wide

/-!
# Deterministic restriction and the four full-input scans

The proposed list of column indices need not be injective or cover any optimum.
Both stored states are bounded even if the final verdict is negative.
-/
noncomputable section
namespace WLMI.PivotBits.Solver
open WLMI.Model WLMI.Height
variable {K : Type} [Field K] {r n m s a b : ℕ} {g : Gauge K}
    {A : Tab K r m} {D F : Tab K r n} {p : Input K r n}

theorem side (h : Table g (Matrix.of D) b) (f : Fin s → Fin n)
    (c : Fin r → Fin (Reduce.Size r s)) :
    Table g (Matrix.of (Reduce.side f c D)) b := by
  obtain ⟨d,hd,hb,h⟩ := h
  refine ⟨d,hd,hb,?_⟩
  intro i e
  rw [Matrix.of_apply,Reduce.side]
  cases Reduce.name f e with
  | some j => exact h i j
  | none =>
    change g.short b (d * (if e = c i then 1 else 0))
    split
    · rw [mul_one]; exact hb
    · rw [mul_zero]; exact g.zero _

theorem rows (h : Table g (Matrix.of A) b) (c : Fin r → Fin m) :
    Table g (Matrix.of (Reduce.rows c A)) b := by
  obtain ⟨d,hd,hb,h⟩ := h
  exact ⟨d,hd,hb,fun i j => h i (c j)⟩

theorem mm {X : Tab K r r} (hx : Table g (Matrix.of X) a) (hd : Table g (Matrix.of D) b) :
    Table g (Matrix.of (MM.mul X D)) (a+b+g.loss+r) := by
  have h := product hx hd
  rw [Fintype.card_fin] at h
  exact h

theorem extend {S : Pair K r (Reduce.Size r s)} (f : Fin s → Fin n)
    (hd : Table g (Matrix.of D) b) (hf : Table g (Matrix.of F) b)
    (hs : Tables g S a) : Tables g (Reduce.extend f D F S) (a+b+g.loss+r) :=
  ⟨mm (rows hs.1 (Reduce.left s)) hd,mm (rows hs.2 (Reduce.right s)) hf⟩

def DataHeight (g : Gauge K) (z : Cert.ProofData K r n) (b : ℕ) :=
  Tables g z.1.1.1 b ∧ Tables g z.1.2.1.1 b

theorem expand {z : Cert.ProofData K r (Reduce.Size r s)} (f : Fin s → Fin n)
    (hd : Table g (Matrix.of p.1) b) (hf : Table g (Matrix.of p.2.1) b)
    (hz : DataHeight g z a) :
    DataHeight g (Reduce.expand f p z) (a+b+g.loss+r) :=
  ⟨extend f hd hf hz.1,extend f hd hf hz.2⟩

variable [DecidableEq K]

/-- Heights at each command boundary in the restricted solver and the full scan.
Each occurrence of `Visited` includes the internal walk on any predecessor data. -/
theorem certify (M : MM.Square) (hr : 0 < r) (hn : r ≤ n) (hs : r ≤ s)
    (p : Input K r n) (f : Fin s → Fin n)
    (hd : Table g (Matrix.of p.1) b) (hf : Table g (Matrix.of p.2.1) b) :
    let x := result Reduce.restrictCode (f,p)
    let z := result Cert.generateCode x
    let y := result (Reduce.expandCode M hr hn) ((f,p),z)
    let ans := result (Reduce.certifyCode M hr hn hs) (f,p)
    Table g (Matrix.of x.1) b ∧ Table g (Matrix.of x.2.1) b ∧
    (∀ S, Visited x S → Tables g S (budget g r b)) ∧
    DataHeight g z (budget g r b) ∧ DataHeight g y (budget g r b+b+g.loss+r) ∧
    (result Reduce.verifyCode (p.2.2,y) = true ↔ Reduce.Pass p.2.2 y) ∧
    ans = result Reduce.verdictCode (p.2.2,y) ∧
    ∀ out, ans = some out → Correct p out := by
  let x := result Reduce.restrictCode (f,p)
  let z := result Cert.generateCode x
  have hd' : Table g (Matrix.of x.1) b := by
    unfold x
    rw [result_eq]
    exact side hd f (Reduce.left s)
  have hf' : Table g (Matrix.of x.2.1) b := by
    unfold x
    rw [result_eq]
    exact side hf f (Reduce.right s)
  have hz : DataHeight g z (budget g r b) :=
    ⟨(generate x).1.height hd' hf',(generate x).2.height hd' hf'⟩
  refine ⟨hd',hf',fun _ h => h.height hd' hf',hz,?_,?_,?_,?_⟩
  · rw [result_eq]
    exact expand f hd hf hz
  · rw [result_eq]
    exact Reduce.verify_true _ _
  · simp only [result_eq]
    rfl
  · intro out he
    rw [result_eq] at he
    exact Reduce.certify_safe he

end WLMI.PivotBits.Solver
