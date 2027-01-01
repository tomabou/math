import RRec
import UElim

/-!
# First-order data for rectangular elimination

The first field of a result gives the common length of its two pivot
vectors. The inverse and all three working matrices are stored arrays.
No transition carries a function closure for an older list of pivots.
-/
set_option autoImplicit false
namespace SymbolicRank.Indexed
open Uniform Uniform.Pivoting

abbrev elimResult {J K : Type} [Ix J] [Ix K] : Image (ElimResult J K) :=
  fun a => both (number a.r) (both (vec idx a.f) (both (vec idx a.g) (mat a.inv)))

abbrev elimState {J K : Type} [Ix J] [Ix K] : Image (State J K) :=
  fun a => both (elimResult a.result) (both (mat a.left) (both (mat a.right) (mat a.residual)))

variable {E : Type} {γ : Env E} {J : E → Type} [∀ w, Ix (J w)]

/-- The index at position zero is new. Every later position refers to
one cell of the old vector. This also handles the first pivot. -/
def Reads.pivotPrepend {r : E → ℕ} {f : ∀ w, Fin (r w) → J w}
    {i : ∀ w, J w} {k : ∀ w, Fin (r w+1)}
    (hi : Index γ i) (hf : Reads γ (fun w => Indexed.vec idx (f w))) (hk : Index γ k) :
    Reads γ (fun w => idx ((Fin.cons (i w) (f w) : Fin (r w+1) → J w) (k w))) := by
  obtain ⟨a,ha⟩ := hi
  obtain ⟨b,hb⟩ := hf
  obtain ⟨t,ht⟩ := hk
  refine ⟨.select (.apply .eq t (.lit 0)) a (.apply .get b (.apply .sub t (.lit 1))),fun w => ?_⟩
  have e : t.eval (γ w) = .num (k w).val := ht w
  simp only [Term.eval_apply,Term.eval_select,Term.eval_lit,e]
  generalize k w = j
  cases j using Fin.cases with
  | zero => exact ha w
  | succ j =>
    have ne : decide (j.succ.val = 0) = false := by simp
    change idx _ (if (Word.flag (decide (j.succ.val = 0))).bool
      then a.eval (γ w) else (b.eval (γ w)).atIdx (j.succ.val - 1))
    rw [Word.bool_flag,ne,if_neg (by decide),Fin.cons_succ]
    exact hb w j

/-- Expand the constant-size formula for one rank-one update. -/
def Makes.pivotCell (pos : Bool) {a p x y : E → Slot}
    (ha : Wire γ a) (hp : Wire γ p) (hx : Wire γ x) (hy : Wire γ y) :
    Makes γ (fun w => cell pos (a w) (p w) (x w) (y w)) (fun _ => wire) := by
  unfold cell
  refine (Makes.div Wire.one hp).bind ?_
  intro D δ σ s u hu
  refine (Makes.mul (hx.sub s) (hy.sub s)).bind ?_
  intro T ε τ t v hv
  refine (Makes.mul (hu.sub t) hv).bind ?_
  intro Z ζ ρ l z hz
  have old := ha.sub (s.trans (t.trans l))
  cases pos
  · exact Makes.subGate old hz
  · exact Makes.add old hz

end SymbolicRank.Indexed
