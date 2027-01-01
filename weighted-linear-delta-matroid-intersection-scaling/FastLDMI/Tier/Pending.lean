import FastLDMI.Tier.Touch

/-! # Consistency before reopening the branches of length zero -/


open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Tier
open Polar Bundle Arbor Motion
noncomputable section

variable {V U K : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
  {P : Book V K} {Y : Bin V K} {C D : V → Prop} {h i j : V}
  {M A N : Polar.Change V K} {e : U → V} {k : U} {q : V → ℤ}
  {x y : Store V K} {u θ : ℤ} {d : Decision V K} {f : V → K}

namespace Move
variable (z : Move P Y x M d u θ)
include z

theorem stage_part (p : rename x d h = h) :
    Tip P Y (fun i => rename x d i = h) h (d.next x.m x.q u) (stageMap x d M) (θ-u)
      (Arbor.replace P.mate x d u h) := by
  classical
  cases s : d.mode h with
  | off =>
    obtain ⟨m,a⟩ := z.old_region p (Or.inr (by rw [s]; decide))
    rw [← a,Arbor.replace,s]; exact .closed (z.still m s)
  | pin =>
    obtain ⟨m,a⟩ := z.old_region p (Or.inr (by rw [s]; decide))
    rw [← a,Arbor.replace,s]; exact z.shorten m s
  | full =>
    obtain ⟨w,a⟩ := z.root_region p s
    rw [a,Arbor.replace,s]
    apply Tip.closed
    by_cases r : Many x d h
    · simpa only [if_pos r] using z.grow s w r
    obtain ⟨m,b⟩ := z.old_region p (Or.inl r)
    simpa only [if_neg r] using z.lengthen s w m (b.trans a) r


theorem pending : Pending P Y (stage P.mate x d u) (stageMap x d M) (θ-u) := by
  obtain ⟨_,_,p⟩ := z.plan
  exact ⟨z.fixed,fun _ => z.stage_part,z.local_new,p.alt,z.between,z.time.price⟩

end Move

end
end FastLDMI.Tier
