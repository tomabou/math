import NR15.Flag.PairGrid

/-! Relate the physical sheet to the true alternating form. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.PairGrid
open NR53 NR15.Run Finset NR15.Root DNS DNS.Spine Numerical
open scoped Classical
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {ι : Type} {T : ι → ℝ} {i j : ℕ}

open NR53.Skew NR15.Root.Flag NR15.Root.Loom
variable {K : Matrix I I F} {h : I → I} {χ : I → Bool}
    {G : Finset I} {b : I} {e : I → ℕ} {x : Input F} {s : Desk}


structure Source (h : I → I) (χ : I → Bool) (e : I → ℕ) (b : I) (s : Desk) : Prop where
  inj : Function.Injective e
  all : Stack.Lists s.1.1 (DNS.names e)
  color : ∀ i, s.1.2 (e i) = χ i
  parent : ∀ i, s.2.1 (e i) = e (h i)
  heavy : s.2.2 = e b

def Answers (K : Matrix I I F) (h : I → I) (χ : I → Bool) (e : I → ℕ) (b : I)
    (x : Input F) :=
  ∀ i j, h i ≠ b → χ i = true ∨ χ j = true → probe x (e i) (e j) = K j i

namespace Source
variable (z : Source h χ e b s)
include z

theorem side (v : I) : light s (e v) = true ↔ h v ≠ b := by
  rw [light,z.parent,z.heavy,decide_eq_true_eq,Ne,Ne,z.inj.eq_iff]

theorem present (i : I) : e i ∈ Tile.names s.1.1 := by
  change e i ∈ (range s.1.1.1).image s.1.1.2
  rw [show (range s.1.1.1).image s.1.1.2 = DNS.names e from z.all.1]
  exact DNS.named e i

end Source

variable (z : Source h χ e b x.1)
    (k : Stars K h)
    (o : ∀ i j, K i j ≠ 0 → χ i = !χ j)
    (a : Answers K h χ e b x)

include z k o a

theorem recovered (i j : I) : cooked x (e i) (e j) = K j i := by
  simp only [correct (z.present i) (z.present j),read,z.color,z.side]
  split
  next t =>
    by_contra u
    have v := o j i (Ne.symm u)
    rw [t] at v
    cases h : χ j <;> simp [h] at v
  next t =>
    have u : χ i = true ∨ χ j = true := by
      cases c : χ i <;> cases d : χ j <;> simp_all
    split
    next r => exact a i j r u
    next r =>
      split
      next l => exact (congrArg Neg.neg (a j i l u.symm)).trans (k.form.entry _ _).symm
      next l => exact (k.inside _ _ ((not_ne_iff.mp l).trans (not_ne_iff.mp r).symm)).symm

theorem stored : Stored K h e χ (seed x) :=
  ⟨z.inj,z.all,z.color,recovered z k o a,z.parent⟩

end NR15.Flag.Ordered.PairGrid

