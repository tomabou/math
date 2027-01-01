import FastLDMI.Rise.Crown

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Rise
open Polar
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {h i j k : V}
  {P R : Rep V K} {A : Matrix V V K} {f r : V → K} {q : V → ℤ}
  {J : Finset V} {T S : Table V K} {b : ℤ}

open Arbor
variable {W : Type} [Fintype W] [DecidableEq W]
  {F G : Input V K} {C : V → Prop} {e : W → V} {L M N : Matrix V V K}
  {B : Bed V K} {U D : Store V K} {s t : V → ℤ}

variable {l : ℤ} {z : W} {g : V → K} {p : V → ℤ}

open Stability

/-- A partial movement starting in a forest which already bounds
each old child with the required precision. -/
structure Climbing (e : W → V) (C : V → Prop) (F G : Input V K)
    (D U : Store V K) (M N : Matrix V V K) (h : V) (g : V → K) (b : ℤ) : Prop where
  new : Forest G C U N
  time : 0 ≤ b
  speed : Bounds e D.q U.q M N b (increase F G e + b)
  source : ∀ i, Source e g M N i ≠ 0 → D.q h + b ≤ U.q (e i)

namespace Climbing
variable (a : Raise F G C) (v : Span C e) (d : Branch F C h q L l g D.toBed M)
  (u : Forest F C D M) (y : Climbing e C F G D U M N h g b)

include a v d u y

theorem finish (t : b = l) : Repaired e C F G (crown h q l g D) U L N := by
  subst b; exact ⟨crown_forest d u,y.new,compare a v d y.new.toSurface y.speed y.source⟩

theorem timed (t : 0 < b) :
    Repaired e C F G (crown h (partialPrice h D.q b) b g D) U L N := by
  exact finish a v (shorten d t) u y rfl

theorem stable (t : 0 < b) (m : C i) (n : C j) (p : i ≠ j) (r : F.mate i ≠ j) :
    |joint D i j + b - joint U i j| ≤ increase F G e := by
  have z := (timed a v d u y t).depth a v m n p r
  rw [crown_joint (shorten d t)] at z
  exact z

theorem one (t : increase F G e < b) (m : C i) (n : C j) : U.m i = U.m j := by
  by_cases p : i = j
  · rw [p]
  by_cases r : F.mate i = j
  · rw [← r,← a.same,y.new.same m]
  have z := stable a v d u y ((a.nonneg v).trans_lt t) m n p r
  have w := joint_nonneg D i j
  by_contra f
  rw [abs_le,show joint U i j = 0 from if_neg f] at z
  omega

theorem stronger (t : 0 < b) :
    ∃ i, C i ∧ D.m i ≠ D.m h ∧ b - increase F G e ≤ joint U i h := by
  obtain ⟨i,m,r⟩ := d.split
  have x : i ≠ h := fun e => r (congrArg _ e)
  have f : F.mate i ≠ h := fun e => r ((u.same m).symm.trans (congrArg _ e))
  have z := stable a v d u y t m d.center x f
  rw [abs_le,show joint D i h = 0 from if_neg r] at z
  exact ⟨i,m,r,by omega⟩
end Climbing


end
end FastLDMI.Rise
