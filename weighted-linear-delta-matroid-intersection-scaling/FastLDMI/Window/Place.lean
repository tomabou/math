import FastLDMI.Window.Depart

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

theorem artificial (i : V) : s.tag (inr i) = inr i :=
  w.valid.input.base.artificial_tag w.stopped w.scan i

theorem special (i j : V) : s.tag (inl i) = inr j ↔ i ∈ t ∧ i = j := by
  by_cases n : i ∈ t
  · simp [w.valid.input.base.terminal_tag w.stopped w.scan n,n]
  obtain ⟨k,_,q⟩ := w.valid.input.base.real w.stopped w.scan.valid n
  simp [n,q]

theorem named (i j : V) :
    (display (stage P.mate x d u) t).hub (inl i) =
      (display (stage P.mate x d u) t).hub (inl j) ↔ rename x d i = rename x d j := by
  have e := arrival w.motion w.valid
  refine ⟨fun k => ?_,fun k => by_contra fun h => e.apart h k⟩
  simp only [display,stage,problem,Motion.head] at k
  split_ifs at k <;> grind

theorem group_all (i j : H V) :
    (display (stage P.mate x d u) t).hub i = (display (stage P.mate x d u) t).hub j ↔
      s.tag i = s.tag j := by
  rcases i with i|i <;> rcases j with j|j
  · rw [w.named,w.motion.rename_iff,w.group]
  · rw [w.artificial,w.special]
    by_cases n : i ∈ t <;> simp [display,problem,Motion.head,n]
  · rw [eq_comm,eq_comm (a := s.tag (inr i)),w.artificial,w.special]
    by_cases n : j ∈ t <;> simp [display,problem,Motion.head,n]
  simp [display,problem,Motion.head,w.artificial]

theorem cell {a : H V} (q : 0 < s.stamp a) :
    let E := display (stage P.mate x d u) t
    E.hub a = a ∨ E.hub a = s.tag a := by
  cases a with
  | inr i => exact ((w.stationary i).not_gt q).elim
  | inl i =>
    by_cases n : i ∈ t
    · right; rw [(w.special i i).mpr ⟨n,rfl⟩]; simp [display,problem,Motion.head,n]
    rcases (w.active _).mp q with ⟨p,m⟩|⟨p,m⟩
    · left; simp [display,problem,Motion.head,n,stage,rename,p,m]
    right
    have k : d.group i ∉ t := by
      intro y
      have b := w.motion.same (w.motion.consistent i)
      rw [(w.valid.shape.special y).1,p] at b
      contradiction
    simp [display,problem,Motion.head,n,stage,rename,p,w.target,mark,k]

end Departure

end
end FastLDMI.Gliding
