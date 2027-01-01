import FastLDMI.Audit.Sites.Local
import FastLDMI.Arms.Restore.Regroup

/-!
During replay the residue is taken from the most recent scan. Its input
is exactly the list obtained by filtering the installed header's rows,
not a re-enumeration of the ambient table.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

open Arms.Restore
variable [DecidableEq K] {D : Finset V} {X : Site V K} {l r : List V}

inductive RegroupRows (h : V → V) (B : Matrix V V K) (D : Finset V)
    (l : List V) (f : V → K) : List V → ℕ → Prop
  | scan {u M j} : u = (dropSelected D l).result →
      InspectRows h B u f M j →
      RegroupRows h B D l f M.rest
        ((dropSelected D l).time+j+steps [.read,.jump,.read,.jump,.read,.read,.write])

theorem regroup_drop (v : l = order d X.zone) (z : RegroupRows h B D l f r m) :
    Regroup d h B D X f r.toFinset m ∧ Ready d r := by
  subst l
  cases z with
  | @scan u M j e b =>
    rw [drop_order] at e
    subst u
    obtain ⟨q,w⟩ := inspect_drop b
    exact ⟨.scan (drop_order _ _ _) q,w.2⟩

theorem regroup_iff (v : l = order d X.zone) :
    Regroup d h B D X f s m ↔
      ∃ r, RegroupRows h B D l f r m ∧ r.toFinset = s ∧ Ready d r := by
  constructor
  · intro z
    subst l
    cases z with
    | scan q b =>
      obtain ⟨M,u,rfl⟩ := inspect_pad b
      exact ⟨_,.scan q.symm u,rfl,(inspect_drop u).2.2⟩
  rintro ⟨r,z,rfl,_⟩
  exact (regroup_drop v z).1

end FastLDMI.Audit.Sites
