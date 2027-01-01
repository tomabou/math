import FastLDMI.Tier.Rewrite.Single

/-! # The saved physical support and its offset after a root change -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Rewrite
open Polar Arbor Sectional Numeric Scaling Traverse
noncomputable section
variable {T I K : Type} [DecidableEq T] [DecidableEq I] [Fintype T] [Fintype I] [Field K]
  {A : Mat (Axes T I) K} {c : Record I} {U t : Finset T} {p : T → ℤ} {w : I → ℤ}
  {P Q : Book (Axes T I) K} {u u₀ : Store (Axes T I) K} {Y Z : Bin (Axes T I) K}
  {M N : Polar.Change (Axes T I) K} {C d : Finset I}
  {D : Finset (Axes T I)} {x : Traverse.State (Axes T I) K}
  {S : Selection (Axes T I) K} {o : Axes T I → ℤ}


def hits (D : Finset (Axes T I)) : Finset I := D.toRight.toLeft

def stamped (c : Record I) (C d : Finset I) (t : Finset T)
    (p : T → ℤ) (w : I → ℤ) : Record I :=
  ⟨c.saved ∆ d,C,c.offset + 2*(∑ i ∈ t,p i) - 2*(∑ i ∈ d,change c.saved w i)⟩

def mark (C : Finset I) : Axes T I → Prop
  | .inr (.inl i) => i ∈ C
  | _ => False

def remark (P : Book (Axes T I) K) (C : Finset I) := {P with visible := mark C}

def Witness (P : Book (Axes T I) K) (c : Record I) (U : Finset T) (p : T → ℤ) (w : I → ℤ) :=
  P.toInput = plant (ledger P.mat U p c w)

theorem stamped_balance (c : Record I) (C d : Finset I) (t : Finset T)
    (p : T → ℤ) (w : I → ℤ) :
    2*total w (stamped c C d t p w).saved + (stamped c C d t p w).offset =
      2*total w c.saved + c.offset + 2*(∑ i ∈ t, p i) := by
  simp only [stamped,sum_change,total]; ring

theorem stamped_target (s : t ⊆ U) :
    axes t d ∆ Tier.target U c = Tier.target (U \ t) (stamped c C d t p w) := by
  rw [Tier.target,Tier.target,← axes_symmDiff,symmDiff_comm d]
  have y : t ∆ (univ \ U) = univ \ (U \ t) := by ext; grind
  rw [y]; rfl

namespace Witness
variable (a : Witness P c U p w)
include a

theorem mate : P.mate = FastLDMI.mate := congrArg Input.mate a

theorem pay : P.pay = Sum.elim (fun _ => 0)
    (Sum.elim (change c.saved w) (change c.saved w)) := congrArg Input.pay a

theorem compatible (C : Finset I) (x : Traverse.State (Axes T I) K) (D : Finset (Axes T I)) :
    Fits (selection (remark P C) x D) All P := by
  refine ⟨fun _ _ => rfl,fun _ _ => rfl,?_⟩
  intro i _
  change P.mate (P.mate i) = i
  rw [a.mate]; rcases i with _|(_|_) <;> rfl

theorem relabel (C : Finset I) : Witness (remark P C) c U p w := a

theorem next (q : Axes T I → ℤ) (o : Axes T I → ℤ) (d : Finset I) (t : Finset T)
    (C : Finset I) :
    Witness ((Selection.mk P (axes t d) q).updated o) (stamped c C d t p w) (U \ t) p w := by
  change Arbor.Input.mk P.mate (flipPrice P.pay (axes t d)) P.mat =
    Arbor.Input.mk FastLDMI.mate (Sum.elim (fun _ => 0)
      (Sum.elim (change (c.saved ∆ d) w) (change (c.saved ∆ d) w))) P.mat
  rw [Arbor.Input.mk.injEq]
  refine ⟨a.mate,?_,rfl⟩
  · ext i
    rcases i with i|(i|i) <;>
      simp [Selection.updated,a.pay,plant,ledger,stamped,flipPrice,change,mem_symmDiff] <;>
      split_ifs <;> first | rfl | omega | tauto


end Witness

end
end FastLDMI.Tier.Rewrite
