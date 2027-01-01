import FastLDMI.Window.Ascend

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Star Scan Polar Bundle Arbor Motion
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype U] [DecidableEq U] {h i j k : V} {B : Matrix V V K}
  {L M : Polar.Change V K} {P : Tier.Book V K} {Y : Tier.Bin V K} {θ : ℤ} {x y : Store V K} {d : Decision V K}
  {u : ℤ} {f g : V → K} {t : Finset V} {z : Trace (H V)}
variable {s : State (H V) K} {c : ℤ} {r : H V → ℕ} {m n : ℕ}
  {v : H V → Option (H V)} {a b : Option (H V)}

namespace Departure
variable (w : Departure x t s P Y L d u c θ)
include w

theorem continued (n : 0 < s.stamp (inl i)) (p : d.step x.m j = 1)
    (e : d.group j ≠ d.group i ∨ d.mode j ≠ .full) :
    tight (d.next x.m x.q u) (d.outer x.B) j i =
    tight x.q (d.transformed x.B) j i := by
  have q := (d.step_neg ..).mpr ((w.active i).mp n)
  rw [tight_apply,tight_apply,Motion.Code.sparse_outer,if_neg (show ¬(d.group j = d.group i ∧ d.mode j = .full) by tauto)]
  simp [Decision.next,p,q,add_assoc,add_left_comm,add_comm]

theorem permanent_eq (n : 0 < s.stamp (inl i)) (p : d.step x.m j = 1)
    (e : d.group j ≠ d.group i ∨ d.mode j ≠ .full) :
    let D := display x t
    let E := display (stage P.mate x d u) t
    Trace.row E (inl j) (some (inl i)) =
      permanent s D (D.c (inl j)) (D.B (inl j)) (some (inl i)) := by
  have a := (arrival w.motion w.valid).before.alt
  dsimp only
  rw [Trace.row,← a.skew,permanent,w.offset n]
  change tight (d.next x.m x.q u) (d.outer x.B) j i =
    tight x.q x.B j i - d.rate i * tight x.q x.B j (d.group i)
  rw [w.continued n p e,w.valid.graded.leading w.valid.bound,Motion.Code.sparse,w.inactive p]
  ring

theorem permanent_artificial (i : V) (a : Option (H V)) :
    let D := display x t
    let E := display (stage P.mate x d u) t
    Trace.row E (inr i) a = permanent s D (D.c (inr i)) (D.B (inr i)) a := by
  have k (j : H V) : (display x t).B (inr i) j = 0 := by cases j <;> rfl
  have l (j : H V) : (display (stage P.mate x d u) t).B j (inr i) = 0 := by cases j <;> rfl
  cases a
  · rfl
  simp only [Trace.row,permanent,k,l,mul_zero,sub_zero,neg_zero]

end Departure

end
end FastLDMI.Gliding
