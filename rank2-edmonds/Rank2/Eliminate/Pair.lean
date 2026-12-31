import Rank2.Eliminate.Context

/-! A term in the variable being eliminated is represented by two
polynomials on each branch. At an inverse gate both possible cases
for its numerator are retained, including inverse of zero. -/
set_option autoImplicit false
namespace Rank2.Synth.Eliminate

structure Ratio where
  num : U
  den : U

namespace Ratio

def of (f : U) : Ratio := ⟨f,.const .one⟩
def neg (p : Ratio) : Ratio := ⟨p.num.neg,p.den⟩
def mul (p q : Ratio) : Ratio := ⟨p.num.mul q.num,p.den.mul q.den⟩
def add (p q : Ratio) : Ratio :=
  ⟨(p.num.mul q.den).add (q.num.mul p.den),p.den.mul q.den⟩
def flip (p : Ratio) : Ratio := ⟨p.den,p.num⟩

end Ratio

variable {K : Type} [Field K]

def Records (x : ℕ → K) (t : Tm) (s u : System) (p : Ratio) : Prop :=
  ∀ z, u.Sat x z → s.Sat x z ∧ (p.den.poly x).eval z ≠ 0 ∧
    (p.num.poly x).eval z = t.eval (prepend z x) * (p.den.poly x).eval z

namespace Records
open Polynomial
variable {x : ℕ → K} {t r : Tm} {s u v : System} {p q : Ratio}

theorem basic {f : U} (h : ∀ z, (f.poly x).eval z = t.eval (prepend z x)) :
    Records x t s s (.of f) := by
  intro z hz
  exact ⟨hz,by simp [Ratio.of,Tm.eval],by simp [Ratio.of,Tm.eval,h]⟩

theorem neg (h : Records x t s u p) : Records x (.neg t) s u p.neg := by
  intro z hz
  obtain ⟨hs,hn,he⟩ := h z hz
  refine ⟨hs,hn,?_⟩
  simp only [Ratio.neg,U.poly_neg,eval_neg,he,Tm.eval,neg_mul]

theorem add (h : Records x t s u p) (j : Records x r u v q) :
    Records x (.add t r) s v (p.add q) := by
  intro z hz
  obtain ⟨hu,hq,hq'⟩ := j z hz
  obtain ⟨hs,hp,hp'⟩ := h z hu
  simp only [Ratio.add,U.poly_add,U.poly_mul,eval_add,eval_mul,Tm.eval,hp',hq']
  exact ⟨hs,mul_ne_zero hp hq,by ring⟩

theorem mul (h : Records x t s u p) (j : Records x r u v q) :
    Records x (.mul t r) s v (p.mul q) := by
  intro z hz
  obtain ⟨hu,hq,hq'⟩ := j z hz
  obtain ⟨hs,hp,hp'⟩ := h z hu
  simp only [Ratio.mul,U.poly_mul,eval_mul,Tm.eval,hp',hq']
  exact ⟨hs,mul_ne_zero hp hq,by ring⟩

theorem zero_inv (h : Records x t s u p) :
    Records x (.inv t) s (u.require true p.num) (.of (.const .zero)) := by
  intro z hz
  obtain ⟨hu,hnum⟩ := (System.yes ..).mp hz
  obtain ⟨hs,hd,he⟩ := h z hu
  have ht := (mul_eq_zero.mp (he.symm.trans hnum)).resolve_right hd
  exact ⟨hs,by simp [Ratio.of,Tm.eval],by simp [Ratio.of,Tm.eval,ht]⟩

theorem nonzero_inv (h : Records x t s u p) :
    Records x (.inv t) s (u.require false p.num) p.flip := by
  intro z hz
  obtain ⟨hu,hnum⟩ := (System.no ..).mp hz
  obtain ⟨hs,_,he⟩ := h z hu
  have ht : t.eval (prepend z x) ≠ 0 :=
    fun h₀ => hnum (by rw [he,h₀,zero_mul])
  refine ⟨hs,hnum,?_⟩
  simp only [Tm.eval,Ratio.flip,he,inv_mul_cancel_left₀ ht]

end Records
end Rank2.Synth.Eliminate
