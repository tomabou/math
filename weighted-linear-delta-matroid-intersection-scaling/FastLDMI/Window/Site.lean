import FastLDMI.Window.Facade

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Star Scan Polar Bundle Arbor Motion
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype U] [DecidableEq U] {h i j k : V} {B : Matrix V V K}
  {L M : Polar.Change V K} {P : Tier.Book V K} {Y : Tier.Bin V K} {θ : ℤ} {x y : Store V K} {d : Decision V K}
  {u : ℤ} {f g : V → K} {t : Finset V} {z : Trace (H V)}

namespace Arrival
variable (w : Arrival x t)
include w

theorem before : Proper (display x t) :=
  Base.proper ⟨w.base.fix,tight_alt w.base.alt x.q,w.base.alone⟩

theorem scatter_same (i : V) : x.m (scatter x i) = x.m i := by
  obtain ⟨_,_,_,_,p⟩ := w.pending; exact p.same _

theorem after : Proper (display (release x) t) := by
  obtain ⟨_,_,_,_,p⟩ := w.pending
  apply Base.proper
  refine ⟨p.fixed_out,tight_alt ?_ _,w.base.alone.inj,?_,?_⟩
  · exact p.alt_out
  · intro i a
    exact w.base.alone.only _ a _ ((p.same _).trans (w.base.alone.fix _ a))
  intro i a j k
  exact w.base.alone.only _ a _ ((p.same _).symm.trans
    ((congrArg x.m k).trans (w.base.alone.fix _ a)))

theorem local_move (m : x.m h = h) (b : below x h = some (y,f)) (v : x.m i = h) : i ∉ t := by
  intro n
  have s : i = h := (show x.m i = i from w.base.alone.fix _ n).symm.trans v
  subst i
  obtain ⟨_,_,_,_,_,p⟩ := w.expires h y f m b
  obtain ⟨j,a,u⟩ := p.split
  exact u (congrArg y.m (w.base.alone.only h n _ a))

theorem local_head (m : x.m h = h) (b : below x h = some (y,f)) (v : x.m i = h) :
    (display (release x) t).hub (inl i) = inl (y.m i) := by
  have k := w.local_move m b v
  change Motion.head (scatter x) t (inl i) = inl (y.m i)
  rw [Motion.head,if_neg k,scatter,below_eq (v.trans m.symm),b]

theorem local_matrix (m : x.m h = h) (b : below x h = some (y,f)) (v : x.m i = h)
    (u : x.m j = h) :
    (display (release x) t).B (inl i) (inl j) = tight y.q y.B i j := by
  obtain ⟨_,_,_,_,p⟩ := w.pending
  obtain ⟨_,g,_,_,q,_⟩ := p.opened b
  have a := v.trans m.symm
  have l := u.trans m.symm
  change tight x.q (reload x) i j = _
  rw [tight_apply,tight_apply,q i a,q j l,reload,of_apply,if_pos (v.trans u.symm),below_eq a,b]
  simp only [decoded]; split
  · split
    · exact Eq.symm (by by_contra n; exact g.border _ _ a l n (by assumption))
    rfl
  rfl

end Arrival

end
end FastLDMI.Gliding
