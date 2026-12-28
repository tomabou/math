import GMP.Local.Trace

/-!
# Reading the coefficient and propagating a single normalization
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset
open Harmonic GMP.Local

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u f : ℕ} {y z : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}
  {C E : SignalSpace n m}

open Sum
open scoped Classical Matrix

theorem read_equation (lit : h.Lit Q) (hi : h.family.keep k i) (loc : h.Locator i Q y)
    (high : h.target i Q < f) (tight : h.day i < h.target i Q + f)
    (v : h.Legal i Q f C) (p : h.projected i Q z ≠ 0) :
    C y = C z * h.weight i Q y := by
  have eq := h.read_low lit hi loc high tight (h.legal_normalize hi v (C z))
    (h.lower_remainder hi p v)
  rw [normalize_eq] at eq
  exact (add_eq_zero_iff_eq_neg.mp eq).trans (CharTwo.neg_eq _)

theorem read_single (lit : h.Lit Q) (hi : h.family.keep k i) (read : h.Readable i Q y)
    (high : h.target i Q < f) (tight : h.day i < h.target i Q + f)
    (v : h.Legal i Q f C) (p : h.projected i Q z ≠ 0) : C z = C y := by
  rw [h.read_equation lit hi read.seat high tight v p,Pf.nonzero _ read.one,mul_one]

structure Adjusted (i : ℕ) (Q : UMP.Selection m) (f : ℕ) (y : Node n m)
    (C : SignalSpace n m) : Prop where
  keep : h.family.keep k i
  high : h.target i Q < f
  loc : h.Locator i Q y
  legal : h.Legal i Q f C
  zero : C y = 0
  carry : h.Under (h.target i Q) C ∨ ∃ E, h.Legal i Q f E ∧ E y ≠ 0

theorem adjusted_at (hi : h.family.keep k i) (read : h.Readable i Q y)
    (high : h.target i Q < f) (v : h.Legal i Q f C) :
    h.Adjusted i Q f y (h.normalizeAt i Q C (C y)) := by
  refine ⟨hi,high,read.seat,h.legal_normalize hi v _,?_,
    .inr ⟨_,h.legal_weight hi _ _,read.one⟩⟩
  rw [normalize_eq,Pf.nonzero _ read.one,mul_one,CharTwo.add_self_eq_zero]

namespace Adjusted

variable {h} (ok : h.Adjusted i Q f y C)

include ok

theorem low (lit : h.Lit Q) : h.LowAt i f C := by
  rcases le_or_gt (h.target i Q + f) (h.day i) with cheap|tight
  · exact h.easy_low (lit _ ok.keep) ok.legal cheap
  rcases ok.carry with small|⟨E,w,on⟩
  · exact h.under_low (lit _ ok.keep) ok.legal small
  obtain ⟨z,nz⟩ := (lit _ ok.keep).seen
  rw [h.read_equation lit ok.keep ok.loc ok.high tight w nz] at on
  have eq := h.read_equation lit ok.keep ok.loc ok.high tight ok.legal nz
  rw [ok.zero,Pf.nonzero _ (mul_ne_zero_iff.mp on).2,mul_one] at eq
  exact h.zero_low ok.keep nz ok.legal eq.symm

theorem next (lit : h.Illuminated Q) (mj : j ∈ h.children i) (eq : h.reaches i Q j) :
    h.Adjusted j Q f y (h.limitTo j C) := by
  have w := (lit.lit _ ok.keep).witness
  have loc := h.next_locator lit ok.keep mj eq ok.loc
  have here := h.located loc
  have legal := h.lower_legal w mj ok.high ok.legal (ok.low lit.lit)
  refine ⟨(h.mem_children.mp mj).1,eq.2.trans_lt ok.high,loc,legal,
    by rw [limitTo,ite_eq_left here,ok.zero],?_⟩
  rw [eq.2]
  rcases ok.carry with small|⟨E,u,on⟩
  · exact .inl (h.under_limit small j)
  rcases le_or_gt (h.target i Q + f) (h.day i) with cheap|tight
  · refine .inr ⟨_,h.lower_legal w mj ok.high u (h.easy_low (lit.lit _ ok.keep) u cheap),?_⟩
    rwa [limitTo,ite_eq_left here]
  exact .inl (h.under_limit (h.under_of_low (ok.low lit.lit) tight) _)

end Adjusted
end GMP.Panels.FrozenChart
