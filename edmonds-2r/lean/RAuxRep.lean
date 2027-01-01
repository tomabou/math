import RSimRead

/-!
# First-order storage for coefficients in the auxiliary field

Each polynomial is a pair of an offset and an array of scalar addresses.
A constant needs only one entry, and the generator needs two. The zero
default of a lookup gives the remaining coefficients. After compression
the numerator and denominator share one array at offsets zero and b+1.
-/
set_option autoImplicit false
namespace SymbolicRank.Indexed
open Uniform Uniform.FractionOps AuxPoly

def coeffBlock (b : ℕ) : Image (Coeffs b) :=
  fun p d => ∀ i, wire (p i) (d.snd.atIdx (d.fst.nat + i.val))

def reprAux (b : ℕ) : Image (Representation b) :=
  fun x => both (coeffBlock b x.num) (coeffBlock b x.den)

variable {E : Type} {γ : Env E} {b : E → ℕ} {x : E → Slot} {p : ∀ w, Coeffs (b w)}

namespace Reads

def coeffView (hp : Reads γ (fun w => coeffBlock (b w) (p w))) : V γ p := by
  intro D δ σ s i hi
  obtain ⟨t,ht⟩ := hp.sub s
  obtain ⟨j,hj⟩ := hi
  refine ⟨.apply .get (.apply .snd t .arg) (.apply .add (.apply .fst t .arg) j),fun w => ?_⟩
  have e : j.eval (δ w) = .num (i w).val := hj w
  simp only [Term.eval_apply,Term.eval_arg,e]
  exact ht w (i w)

def denseBlock (hp : Reads γ (fun w => Indexed.vec wire (p w))) :
    Reads γ (fun w => coeffBlock (b w) (p w)) := by
  refine ((Num.lit 0).join hp).weaken ?_
  intro w d h i
  have zero : d.fst = .num 0 := h.1
  rw [zero,show (Word.num 0).nat = 0 from rfl,Nat.zero_add]
  exact h.2 i

def splitAux {v : ∀ w, Col (b w) → Slot} (hb : Num γ b)
    (hv : Reads γ (fun w => Indexed.vec wire (v w))) :
    Reads γ (fun w => reprAux (b w) (splitPair (v w))) := by
  refine Reads.join (((Num.lit 0).join hv).weaken ?_) ((hb.succ.join hv).weaken ?_)
  · intro w d h i
    have zero : d.fst = .num 0 := h.1
    rw [zero,show (Word.num 0).nat = 0 from rfl,Nat.zero_add]
    exact h.2 (.inl i)
  · intro w d h i
    have off : d.fst = .num (b w + 1) := h.1
    rw [off]
    exact h.2 (.inr i)

private def literalBlock (h : Wire γ x) (_ : Num γ b) :
    Reads γ (fun w => coeffBlock (b w) (Representation.monomial (b w) 0 (x w))) := by
  obtain ⟨t,ht⟩ := h
  refine ⟨.apply .pair (.lit 0) (.apply .push .empty t),fun w i => ?_⟩
  have e : t.eval (γ w) = .wire (x w) := ht w
  change (Word.vec #[t.eval (γ w)]).atIdx (0 + i.val) =
    .wire (if i.val = 0 then x w else 0)
  rw [e,Nat.zero_add]
  by_cases h0 : i.val = 0
  · rw [h0,if_pos rfl]
    rfl
  · rw [if_neg h0]
    change (#[Word.wire (x w)][i.val]?).getD (.wire 0) = _
    rw [Array.getElem?_eq_none (by simp; omega)]
    rfl

def constantAux (h : Wire γ x) (hb : Num γ b) :
    Reads γ (fun w => reprAux (b w) (Representation.constant (b w) (x w))) :=
  (literalBlock h hb).join (literalBlock Wire.one hb)

def genAux (hb : Num γ b) :
    Reads γ (fun w => reprAux (b w) (Representation.gen (b w))) := by
  refine Reads.join ?_ (literalBlock Wire.one hb)
  refine ⟨.apply .pair (.lit 0) (.apply .push (.apply .push .empty .zero) .one),fun w i => ?_⟩
  change (Word.vec #[.wire 0,.wire 1]).atIdx (0 + i.val) =
    .wire (if i.val = 1 then 1 else 0)
  rw [Nat.zero_add]
  by_cases h1 : i.val = 1
  · rw [h1,if_pos rfl]
    rfl
  · rw [if_neg h1]
    by_cases h0 : i.val = 0
    · rw [h0]
      rfl
    · change (#[Word.wire 0,.wire 1][i.val]?).getD (.wire 0) = _
      rw [Array.getElem?_eq_none (by simp; omega)]
      rfl

end Reads
end SymbolicRank.Indexed
