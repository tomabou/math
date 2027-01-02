import NR15.Tier.OddCapacity
import NR15.Tier.Splice

/-! Translate marked prices back to the old filtration, with reverse
cardinality priority within a level. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Deal
open NR53 NR53.Skew NR53.Phys NR53.Branched NR53.Wedge
open NR15.Digit NR15.Tier.SignedTerminal
open Finset Classical Matrix Set
open scoped symmDiff
variable {F : Type} [Field F] [DecidableEq F] {x : Hand F}
  {Z : Chart.Form F (pairs x)} {σ : ℝ}

namespace Positive
variable (p : Positive x Z) (s : Passes F σ)
variable {T : Selection (pairs x) → Option (Axis x) → F}
  {key : Selection (pairs x) → ℤ}

def Refines (key : Selection (pairs x) → ℤ) :=
  ∀ V U, key V < key U →
    NR53.cost (p.task.final s) (selected x ∆ V) ≤
    NR53.cost (p.task.final s) (selected x ∆ U)

theorem refine (k : p.Refines s key) (l : ∀ V, Response F (check x Z (column x) V) (T V))
    (V U : Selection (pairs x)) (nz : T V ≠ 0) (h : key V < key U) :
    toll x V ≤ toll x U ∧ (toll x V = toll x U → U.card ≤ V.card) := by
  obtain ⟨a,b⟩ := odd_count p (l V) nz
  have u := p.task.refine_order s (J:=V) (K:=U) a b (k V U h)
  rw [toll,toll,fee_sum,fee_sum]
  change 2*p.task.offset V ≤ 2*p.task.offset U ∧ (2*p.task.offset V = 2*p.task.offset U → _)
  exact ⟨mul_le_mul_of_nonneg_left u.1 (by decide),fun w => u.2 (by omega)⟩

theorem selected_profiles {y : Output} (o : (p.test s).Correct y)
    (l : ∀ V, Response F (check x Z (column x) V) (T V)) :
    ∃ key : Selection (pairs x) → ℤ, Exterior.Price key ∧ p.Refines s key ∧
      Set.range (labels (pairs x) y) = greedy F T key := by
  obtain ⟨key,U,b,c,h,e⟩ := o.order
  refine ⟨key,b,?_,e.trans ?_⟩
  · intro V W q
    have u := c V W q
    change NR53.cost (p.task.final s) ((p.task.result s).1.decode (p.task.result s).2.1 ∆ V) ≤
      NR53.cost (p.task.final s) ((p.task.result s).1.decode (p.task.result s).2.1 ∆ W) at u
    rw [p.stable s] at u
    exact u
  · exact greedy_of_rescale F (fun V => (h V).ratio (l V)) key
end Positive

theorem projected_order {I L : Type} {a : I → ℤ} {c : L → ℤ}
    {v : L → I → F} {key : L → ℤ} {w : L → ℕ} (inj : Function.Injective key)
    (ord : ∀ V U, v V ≠ 0 → key V < key U → c V = c U → w U ≤ w V) :
    BlockOrder F (equalPart a c v) key w := by
  have idm (U V : L) (e : c U = c V) :
      layer F a (c U) (equalPart a c v V) = equalPart a c v V := by
    ext i
    by_cases h : a i = c V <;> simp [layer,equalPart,e,h]
  intro U _
  refine ⟨layer F a (c U),idm U U rfl,?_⟩
  intro V h
  by_cases e : c U = c V
  · rw [idm U V e]
    by_cases z : v V = 0
    · left
      exact (congrArg (layer F a (c V)) z).trans (map_zero _)
    right
    exact ⟨h.eq_or_lt.elim (fun y => by rw [inj y]) (fun y => ord V U z y e.symm),rfl⟩
  left
  ext i
  change (if a i = c U then (if a i = c V then _ else _) else _) = (0:F)
  split_ifs with h k <;> first | rfl | exact (e (h.symm.trans k)).elim

end NR15.Tier.Deal
