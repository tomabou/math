import WLMI.Recursion.LongLevel

/-! # Solving the real-weight paired problem up to the sixth power of the rank -/

noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Skin.Long
open Function Model LV WLMI.Flag WLMI.Flag.Tiers
variable {K : Type} [Field K] [DecidableEq K] {n r u J L i s d m j k h l N a b c g t B : ℕ}

def Whole (n r u J L B D i : ℕ) :=
  Split.CallBound n r (samples L) (plan J L i) none
    (n*budget B u D i) (risk J L i) (n*budget B u D i)

variable {F : Sharp} {W : Spine.Supply} {M : MM.Shapes} {S : MM.Square} {D : ℕ}
namespace Rates
variable (p : Rates F W M S L B) (e : Region n r u J L)
include p e

def compact (ho : Local.close n r) (i D : ℕ) : Whole n r u J L B D i := by
  have he : Local.Size n r u L := ⟨e.hr,e.big,e.rank,ho,e.top⟩
  have hg := relax (Local.run F W M S he) (by decide) J i
  have ht := Nat.mul_le_mul_left n (p.close e i D)
  exact hg.weaken ht (base J L i) ht

def opening (hi : i < 100) (h : Whole (child n r u J) r u J L B D i) :
    let A := budget B u D i
    let t := purse B n u
    let x := cut n r u
    Split.CutBound n r (samples L) (plan J L (i+1)) none (child n r u J)
      (Local.outlay (128*J) x t A) (2*risk J L i) (Local.openingTape (128*J) x t A) := by
  have he := p.lift e hi e.child_le h le_rfl
  exact he.weaken le_rfl
    (Nat.add_le_add le_rfl (Nat.mul_le_mul (min_le_right ..) (Nat.le_mul_of_pos_left _ (by decide))))
    le_rfl (Nat.add_le_add (Nat.mul_le_mul_right _ (min_le_right ..)) le_rfl)

variable (Z : Menu.Stock (samples L) L (L^D))
include Z

def advance (hi : i < 100) (h : Whole (child n r u J) r u J L B D i) :
    Whole n r u J L B D (i+1) := by
  have hk := e.cut_le
  have hf := p.enough e.unit D i
  have ht := p.covered e D i
  have hd := (p.digit e Z e.pos le_rfl hi i).weaken le_rfl (Long.low J L i) le_rfl
  have he := Split.combine (fun o => p.tools (K:=o.El) e i) (by together []) (by have := e.log; omega) (p.opening e hi h) hd (p.adaptive e Z hi)
  have hh := Nat.mul_le_mul_left n (p.pay_next e.toScale u D i)
  exact he.weaken ((Local.round_bound e.pos hk hf ht).trans hh)
    ((Nat.mul_le_mul_left _ (by omega)).trans (e.level hk i))
    ((Local.tape_bound e.pos hk hf ht).trans hh)

def solve (hi : i ≤ 100) (hs : n ≤ r*u^i) : Whole n r u J L B D i := by
  induction i generalizing n with
  | zero =>
    rw [pow_zero,mul_one] at hs
    exact p.compact e ((Nat.pow_le_pow_left hs 10).trans e.localBase.shape) 0 D
  | succ i ih =>
    refine if ho : n^10 ≤ r^11 then ?_ else ?_
    · exact p.compact e ho _ _
    have hc := e.inside e.child_pos e.child_le
    have hd : child n r u J ≤ r*u^i := by
      rw [pow_succ,← mul_assoc] at hs
      exact Nat.le_of_mul_le_mul_right ((e.smaller ho).trans hs) e.unit
    exact p.advance e Z hi (ih hc (by omega) hd)

end Rates
end WLMI.Skin.Long
