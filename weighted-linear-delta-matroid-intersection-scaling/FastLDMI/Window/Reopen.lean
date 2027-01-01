import FastLDMI.Window.Retain
import FastLDMI.DTree.Force
import FastLDMI.Tier.Advance
import FastLDMI.Tier.Clipped

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Star Scan Polar Bundle Arbor Motion
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype U] [DecidableEq U] {h i j k : V} {B : Matrix V V K}
  {L M : Polar.Change V K} {P : Tier.Book V K} {Y : Tier.Bin V K} {θ : ℤ} {x y : Store V K} {d : Decision V K}
  {u : ℤ} {f g : V → K} {t : Finset V} {z : Trace (H V)}

/-!
# A common crossing interface for ordinary and protected motions

Every ordinary move is an instance of the protected move with no
held roots. The stronger invariant permits a single search argument
in both bands.
-/

omit [Fintype V] [DecidableEq V] [Field K] in
theorem unheld {C : V → Prop} (a : Twig V K) (n : ∃ i, C i) :
    Tier.Guard .empty C h a θ := by
  induction a generalizing C h θ with
  | point | pair => trivial
  | fork l f x g ih =>
    have b : ¬ Tier.Pinned (K := K) Tier.Bin.empty C h := by
      obtain ⟨i,p⟩ := n
      exact fun t => nomatch (show none = some h from t i p)
    rw [Tier.Guard,if_neg b]
    exact fun i v => ih _ ⟨i,v,rfl⟩

theorem ordinary {Q : Arbor.Input V K} (v : Arbor.Change Q x B d u) (n : u ≤ θ) :
    ∃ M, Tier.Move (Tier.plain Q) .empty x M d u θ ∧ slide x.B * M = screen B Q.mat := by
  obtain ⟨M,p,k⟩ := Tier.enter v.old v.alt
  exact ⟨M,⟨p,fun i _ => unheld _ ⟨i,trivial,rfl⟩,n,v.time,v.plan,v.point⟩,k⟩

end
end FastLDMI.Gliding
