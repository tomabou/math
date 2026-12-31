import Rank2.Internal.Flash

/-! The fixed list of open conditions attached to a quadruple of
leaves. Slot zero is the site to be moved. Repeated slots are allowed. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star.Flash
open SquareF

structure QuotF where
  n : P
  d : P

variable {K : Type} [Field K] [DecidableEq K] {a b c u α β t : K} {W Z : Cells 5 K}
    {H : Data K} {M : Mat2 K} {i j : Fin 5} {s r : QuotF}

def QuotF.vals (s : QuotF) (H : Data K) (t a : K) :=
  s.d.atValue H t ≠ 0 ∧ s.n.atValue H t = s.d.atValue H t * a

def QuotF.add (s r : QuotF) : QuotF :=
  ⟨.add (.mul s.n r.d) (.mul r.n s.d),.mul s.d r.d⟩

def QuotF.mul (s r : QuotF) : QuotF :=
  ⟨.mul s.n r.n,.mul s.d r.d⟩

def QuotF.test (s r : QuotF) : P := .sub (.mul s.n r.d) (.mul r.n s.d)

theorem QuotF.vals.add (hs : s.vals H t a) (hr : r.vals H t b) :
    (s.add r).vals H t (a+b) := by
  simp only [vals,QuotF.add,PowerF.at_add,PowerF.at_mul,hs.2,hr.2]
  exact ⟨mul_ne_zero hs.1 hr.1,by ring⟩

theorem QuotF.vals.mul (hs : s.vals H t a) (hr : r.vals H t b) :
    (s.mul r).vals H t (a*b) := by
  simp only [vals,QuotF.mul,PowerF.at_mul,hs.2,hr.2]
  exact ⟨mul_ne_zero hs.1 hr.1,by ring⟩

theorem QuotF.vals.test (hs : s.vals H t a) (hr : r.vals H t b) :
    (s.test r).atValue H t = 0 ↔ a = b := by
  rw [QuotF.test,PowerF.at_sub,PowerF.at_mul,PowerF.at_mul,hs.2,hr.2,
    show s.d.atValue H t * a * r.d.atValue H t - r.d.atValue H t * b * s.d.atValue H t =
      (s.d.atValue H t * r.d.atValue H t) * (a-b) by ring]
  exact (mul_eq_zero_iff_left (mul_ne_zero hs.1 hr.1)).trans sub_eq_zero

def ent (i j : Fin 5) (p q : Fin 2) : QuotF := ⟨numerator i j p q,denominator i j⟩
def trQ (i j : Fin 5) : QuotF := ⟨SquareF.trace (numerator i j),denominator i j⟩
def detQ (i j : Fin 5) : QuotF :=
  ⟨SquareF.det (numerator i j),.mul (denominator i j) (denominator i j)⟩
def adjQ (i j : Fin 5) (p q : Fin 2) : QuotF :=
  ⟨SquareF.adj (numerator i j) p q,denominator i j⟩
def scQ (i j : Fin 5) (p q : Fin 2) : QuotF :=
  ⟨.mul (numerator i j 0 0) (SquareF.unit _ p q),denominator i j⟩

theorem Represents.ent (h : Represents H t i j M) (p q : Fin 2) :
    (ent i j p q).vals H t (M p q) :=
  ⟨h.1,by rw [Flash.ent]; simp only [ev_cell,h.2,Matrix.smul_apply,smul_eq_mul]⟩

theorem Represents.sc (h : Represents H t i j M) (p q : Fin 2) :
    (scQ i j p q).vals H t ((diag M • (1 : Mat2 K)) p q) := by
  refine ⟨h.1,?_⟩
  simp only [scQ,PowerF.at_mul,ev_cell,ev_unit,h.2,Matrix.smul_apply,smul_eq_mul,diag,mul_assoc]

theorem Represents.adj (h : Represents H t i j M) (p q : Fin 2) :
    (adjQ i j p q).vals H t (M.adjugate p q) := by
  refine ⟨h.1,?_⟩
  have he (a : K) : (a • M).adjugate = a • M.adjugate := by
    simpa using adj_linear 0 M a
  simp only [adjQ,ev_cell,ev_adj,h.2,he,Matrix.smul_apply,smul_eq_mul]

theorem Represents.trace (h : Represents H t i j M) :
    (trQ i j).vals H t (M.trace) := by
  refine ⟨h.1,?_⟩
  simp only [trQ,ev_trace,h.2,Matrix.trace_smul,smul_eq_mul]

theorem Represents.det (h : Represents H t i j M) :
    (detQ i j).vals H t (M.det) := by
  simp only [detQ,QuotF.vals,ev_det,PowerF.at_mul,h.2,Matrix.det_smul,Fintype.card_fin,pow_two]
  exact ⟨mul_ne_zero h.1 h.1,trivial⟩

abbrev Cond := (Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2) ⊕ Bool

def condition : Cond → P
  | .inl (p,q) => (ent 1 2 p q).test (scQ 1 2 p q)
  | .inr (.inl (p,q)) => (ent 2 1 p q).test (adjQ 1 2 p q)
  | .inr (.inr (.inl (p,q))) => (ent 1 2 p q).test (ent 3 4 p q)
  | .inr (.inr (.inr true)) => (trQ 1 2).test ((ent 3 4 0 0).add (ent 4 3 0 0))
  | .inr (.inr (.inr false)) => (detQ 1 2).test ((ent 3 4 0 0).mul (ent 4 3 0 0))

def goal (W : Cells 5 K) : Cond → Prop
  | .inl (p,q) => W 1 2 p q = (diag (W 1 2) • (1 : Mat2 K)) p q
  | .inr (.inl (p,q)) => W 2 1 p q = (W 1 2).adjugate p q
  | .inr (.inr (.inl (p,q))) => W 1 2 p q = W 3 4 p q
  | .inr (.inr (.inr true)) => (W 1 2).trace = diag (W 3 4) + diag (W 4 3)
  | .inr (.inr (.inr false)) => (W 1 2).det = diag (W 3 4) * diag (W 4 3)

theorem condition_spec (h : ∀ i j, Represents H t i j (W i j)) (c : Cond) :
    (condition c).atValue H t = 0 ↔ goal W c := by
  rcases c with ⟨p,q⟩|⟨p,q⟩|⟨p,q⟩|(_|_)
  · exact ((h 1 2).ent p q).test ((h 1 2).sc p q)
  · exact ((h 2 1).ent p q).test ((h 1 2).adj p q)
  · exact ((h 1 2).ent p q).test ((h 3 4).ent p q)
  · exact (h 1 2).det.test (((h 3 4).ent 0 0).mul ((h 4 3).ent 0 0))
  · exact (h 1 2).trace.test (((h 3 4).ent 0 0).add ((h 4 3).ent 0 0))

end Rank2.Internal.Star.Flash
