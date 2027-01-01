import RAuxRep
import RMatrix

/-!
# Shifted reads, products and zero tests

Two comparisons check whether i − j lies in the coefficient block.
Every inner product then uses the same shifted read expression for all
degrees. The underlying tabulation and scan loops remain explicit.
-/
set_option autoImplicit false
namespace SymbolicRank.Indexed
open Uniform Uniform.FractionOps

variable {E : Type} {γ : Env E} {b : E → ℕ}
    {p q : ∀ w, Coeffs (b w)} {a : ∀ w, Representation (b w)}

def Reads.coeffShift {i j : E → ℕ} (hb : Num γ b)
    (hp : Reads γ (fun w => coeffBlock (b w) (p w))) (hi : Num γ i) (hj : Num γ j) :
    Wire γ (fun w => shifted (p w) (i w) (j w)) := by
  obtain ⟨x,hx⟩ := hp
  obtain ⟨k,hk⟩ := hi.minus hj
  obtain ⟨c,hc⟩ := ((hi.lt hj).not).and ((hi.minus hj).lt hb.succ)
  let off := Term.apply .add (.apply .fst x .arg) k
  refine ⟨.select c (.apply .get (.apply .snd x .arg) off) .zero,fun w => ?_⟩
  have eq : c.eval (γ w) = .flag
      ((!decide (i w < j w)) && decide (i w - j w < b w + 1)) := hc w
  have sub : k.eval (γ w) = .num (i w - j w) := hk w
  change Term.eval _ _ = Word.wire _
  simp only [Term.eval_select,Term.eval_apply,Term.eval_arg,Term.eval_zero,eq,
    Word.bool_flag,Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,
    Nat.not_lt,decide_eq_true_eq,shifted,off,sub]
  by_cases le : j w ≤ i w
  · rw [if_pos le]
    by_cases lt : i w - j w < b w + 1
    · rw [dif_pos lt,if_pos ⟨le,lt⟩]
      exact hx w ⟨_,lt⟩
    · rw [dif_neg lt,if_neg (fun h => lt h.2)]
  · rw [if_neg le,if_neg (fun h => le h.1)]

namespace Makes

def auxTest (hb : Num γ b) (ha : Reads γ (fun w => reprAux (b w) (a w))) :
    Makes γ (fun w => Job.auxTest (a w)) (fun _ => bit) := by
  unfold Job.auxTest
  refine every (I := fun w => Fin (b w + 1)) hb.succ ?_
  intro D δ σ s i hi
  exact isZero (ha.left.coeffView s i hi)

def coeffProduct (hb : Num γ b) (hp : Reads γ (fun w => coeffBlock (b w) (p w)))
    (hq : Reads γ (fun w => coeffBlock (b w) (q w))) :
    Makes γ (fun w => product (p w) (q w)) (fun _ => vec wire) := by
  unfold product
  refine tab (I := fun w => Fin (2*b w+1)) ((Num.lit 2).mul hb).succ ?_
  intro D δ σ s i hi
  refine dot (I := fun w => Fin (b (σ w)+1)) (hb.sub s).succ ?_ (hp.coeffView.sub s)
  intro T ε τ t j hj
  exact Reads.coeffShift (hb.sub (s.trans t)) (hq.sub (s.trans t)) (hi.sub t) hj

def coeffCombine {x y : ∀ w, Coeffs (2*b w)} (plus : Bool) (hb : Num γ b)
    (hx : Reads γ (fun w => vec wire (x w))) (hy : Reads γ (fun w => vec wire (y w))) :
    Makes γ (fun w => combine plus (x w) (y w)) (fun _ => vec wire) := by
  unfold combine
  refine tab (I := fun w => Fin (2*b w+1)) ((Num.lit 2).mul hb).succ ?_
  intro D δ σ s i hi
  cases plus
  · exact subGate (hx.vec s i hi) (hy.vec s i hi)
  · exact add (hx.vec s i hi) (hy.vec s i hi)

end Makes
end SymbolicRank.Indexed
