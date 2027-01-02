import NR15.Root.DecayPop
import NR15.Root.HallPrior

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Decay
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur

open Hall Cargo
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {K B : Matrix I I F} {S T X Q D U : Finset I}
    {h k d : I → I} {χ : I → Bool} {ρ : I → ℕ} {x y z : I} {i j n : ℕ}
    {R V H P J : Finset ℕ} {e e' : ℕ → Role I F} {t : Bool → I}

variable (w : Morph K B h k ρ d S X T)

open scoped Classical in
def anchor (k : I → I) (T : Finset I) (x : I) :=
  if p : ∃ z ∈ T, k z = x ∧ z ≠ x then p.choose else x

def retreat (h k : I → I) (T : Finset I) (x : I) :=
  if x = k x then h (anchor k T x) else x
theorem retreat_arm (p : x ≠ k x) : retreat h k T x = x :=
  ite_eq_right p

include w

theorem retreat_center (p : x ∈ T) (a : x ≠ k x) :
    retreat h k T (k x) = h x := by
  have g : ∃ z ∈ T, k z = k x ∧ z ≠ k x := ⟨_,p,rfl,a⟩
  rw [retreat,if_pos (w.after.idem _).symm,anchor,dif_pos g]
  obtain ⟨q,m,n⟩ := g.choose_spec
  exact (w.class_of q (by rw [m];exact n) p a).mp m

theorem retreat_closed (c : AllOrNone h Q) (p : x ∈ carry k T Q) :
    retreat h k T x ∈ Q := by
  obtain ⟨z,b,u,a,rfl|rfl⟩ := mem_carry.mp p
  · rw [retreat_center w b a]
    exact c _ u _ (w.before.idem _)
  rw [retreat_arm a]; exact u

theorem retreat_inj : Set.InjOn (retreat h k T) T := by
  intro x p y q l
  obtain ⟨z,c,e⟩ := w.after.arms _ p
  obtain ⟨z',c',e'⟩ := w.after.arms _ q
  have b := w.after.all _ p _ c
  have b' := w.after.all _ q _ c'
  have r : z ≠ k z := by rw [c];exact e
  have r' : z' ≠ k z' := by rw [c'];exact e'
  by_cases m : x = k x
  · rw [show x = k z from m.trans c.symm,retreat_center w b r] at l
    by_cases n : y = k y
    · rw [show y = k z' from n.trans c'.symm,retreat_center w b' r'] at l
      exact m.trans (c.symm.trans (((w.class_of b r b' r').mpr l).trans (c'.trans n.symm)))
    rw [retreat_arm n] at l
    exact False.elim ((w.out _ q n).2 (l.symm.trans ((w.before.idem _).symm.trans (congrArg h l))))
  rw [retreat_arm m] at l
  by_cases n : y = k y
  · rw [show y = k z' from n.trans c'.symm,retreat_center w b' r'] at l
    exact False.elim ((w.out _ p m).2 (l.trans ((w.before.idem _).symm.trans (congrArg h l.symm))))
  exact l.trans (retreat_arm n)

end NR15.Root.Decay
