import FastLDMI.Tier.Advance
import FastLDMI.World.Separate

/-! # Locations and prices across partially sealed movements -/


open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Tier
open Polar Bundle Arbor Motion
noncomputable section

variable {V U K : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
  {P : Book V K} {Y : Bin V K} {C D : V → Prop} {h i j : V}
  {M A N : Polar.Change V K} {e : U → V} {k : U} {q : V → ℤ}
  {x y : Store V K} {u θ : ℤ} {d : Decision V K} {f : V → K}

variable {R S : Type} {t : Finset V} {p : Decision V K}
  {g : V → R} {r : R → R → ℤ} {b : V → S} {s : S → S → ℤ} {a : V → ℤ}

namespace Pending

theorem inherit_place (b : Pending P Y x M θ) (j : Placed g r x.toBed)
    (zero : ∀ i, r (g i) (g i) = 0) : Placed g r (release x).toBed := by
  refine ⟨fun i => (j.fixed _).symm.trans ?_,?_⟩
  · change g (x.m (scatter x i)) = _
    rw [b.same,j.fixed]
  intro i k n
  change reload x i k ≠ 0 at n
  by_cases z : g i = g k
  · have v := b.price_out n
    rw [z,zero]
    change 0 ≤ x.q i + x.q k
    rw [Pi.neg_apply] at v
    omega
  have h : x.m i ≠ x.m k := fun y => z (by rw [← j.fixed i,y,j.fixed])
  rw [reload,of_apply,if_neg h] at n
  refine j.price.transfer (r := fun _ => 0) ?_ (fun _ _ t => ?_) ?_ z n
  · intro l m u
    rw [← j.fixed l,show x.m l = x.m m from b.undo_ok.localBack u,j.fixed]
  · rw [add_zero]; exact b.allowed t
  intro i k _; simp


end Pending

namespace Move
variable (z : Move P Y x M p u θ) (sc : Scope x.m g t p)
    (ret : Retreat g r b s a u t)
include z sc ret

theorem limit (i : V) : x.q i ≤ p.next x.m x.q u i + a i := by
  rw [Decision.next]
  have w := ret.nonneg i
  have y := z.time.positive
  rcases p.options x.m i with b|b|b
  · have v : p.mode i ≠ .off := fun n => by have := (p.step_zero x.m i).mpr n; omega
    obtain ⟨j,r,n⟩ := sc.live v
    have := ret.live i j r n
    rw [b,mul_neg_one]; omega
  · rw [b,mul_zero]; omega
  · rw [b,mul_one]; omega

theorem temporary (j : Placed g r x.toBed) : Placed b s (stage P.mate x p u).toBed := by
  constructor
  · intro i; apply ret.same
    change g (rename x p i) = _
    rw [← sc.group (rename x p i),z.rename_group,sc.group]
  intro i k n
  change p.outer x.B i k ≠ 0 at n
  by_cases y : g i = g k
  · rw [ret.same y,ret.zero]
    change 0 ≤ p.next x.m x.q u i + p.next x.m x.q u k
    have := z.time.price n
    rw [Pi.neg_apply] at this; omega
  refine j.price.transfer (A := p.back) ?_ ?_ ret.distance y (p.outside n).2
  · intro l m b
    rw [← sc.group l,z.consistent.localBack b,sc.group]
  intro l m b
  obtain ⟨_,_,w⟩ := z.plan
  rw [w.graded.entry b]
  exact z.limit sc ret m

theorem placed (j : Placed g r x.toBed) : Placed b s (Arbor.advance P.mate x p u).toBed :=
  z.pending.inherit_place (z.temporary sc ret j) ret.zero


end Move

end
end FastLDMI.Tier
