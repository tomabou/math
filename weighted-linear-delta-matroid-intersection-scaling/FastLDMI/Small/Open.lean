import FastLDMI.Small.Clips

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Small
open Arbor Polar Motion Isle Stability Rise
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {d : Decision V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}
variable {W : Type} [Fintype W] [DecidableEq W] {B A n r fee : ℕ} {D : Finset V}

theorem Loose.release (w : Loose r x) (v : Pending P x L) :
    Loose r (Arbor.release x) := by
  intro i a
  change scatter x i = i at a
  change Under r (fun j => scatter x j = i) (recover x i)
  have q : Under r (fun j => scatter x j = scatter x i) (recover x (scatter x i)) := by
    have z : Under r (fun j => x.m j = x.m i) (x.nodes (x.m i)) := w _ (v.fixed i)
    cases y : below x i with
    | none =>
      have e : (fun j => scatter x j = scatter x i) = (fun j => x.m j = x.m i) := by
        ext j
        by_cases t : x.m j = x.m i
        · simp [scatter,below_eq t,t,y]
        exact iff_of_false (v.apart t) t
      rw [e,recover,below_eq (v.same i),y,show scatter x i = x.m i by simp [scatter,y]]
      exact z
    | some w =>
      obtain ⟨x₀,g⟩ := w
      rw [v.released_region y,recover,below_eq (v.same i),y,v.scatter_on y rfl]
      unfold below at y
      generalize x.nodes (x.m i) = t at z y
      cases t with
      | point | pair => contradiction
      | fork l f b a =>
        rw [packet] at y
        split at y
        · cases y
          exact under (z _ _ _ _ rfl i rfl)
        contradiction
  rwa [a] at q

theorem Knots.interm (k : Knots r x) (z : Arbor.Change P x L d u) (C : Finset V) (m : V → V) :
    Loose r (Grove.layer C m x d u) := by
  intro h n
  change rename x d h = h at n
  change Under r (fun j => rename x d j = h) (Grove.node C m x d u h)
  cases s : d.mode h with
  | off =>
    obtain ⟨w,t⟩ := z.old_region n (.inr (by rw [s]; decide))
    rw [← t,Grove.node,s]
    exact under (k _ w)
  | pin =>
    obtain ⟨w,t⟩ := z.old_region n (.inr (by rw [s]; decide))
    rw [← t,Grove.node,s]
    exact Under.short (under (k _ w)) _
  | full =>
    rw [Grove.node,s]
    by_cases g : Many x d h
    · obtain ⟨w,t⟩ := z.root_region n s
      rw [t,if_pos g]
      intro l f b a e
      cases e
      intro i j
      have eq : region (Arbor.Group d h) x.m (x.m i) = (fun j => x.m j = x.m i) := by
        ext a
        exact ⟨And.right,fun b => ⟨by unfold Arbor.Group; rw [← z.stable a,b,z.stable]; exact j,b⟩⟩
      rw [eq]
      exact k _ (z.old.fixed i trivial)
    obtain ⟨w,t⟩ := z.old_region n (.inl g)
    rw [← t,if_neg g]
    exact Under.long (under (k _ w)) _ _ _

theorem Knots.clean (k : Knots r x) (z : Scene P C x L)
    (w : Hunt.Action x.m x.B x.q p f C d) :
    Knots r (Grove.clean C P.mate x d 1) :=
  ((k.interm (z.change w) C P.mate).release (Grove.Unit.interim z w)).prune
    (Grove.Unit.after z w).forest


end
end FastLDMI.Small
