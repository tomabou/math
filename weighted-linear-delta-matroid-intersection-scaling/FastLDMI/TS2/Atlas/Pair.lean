import FastLDMI.TS2.Atlas.Stable
import FastLDMI.TS2.Probe.Work
import FastLDMI.TS2.Cross.Finish

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
namespace Atlas

open Physical
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {P : Input V K} {L M J : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C D U F : V → Prop} {h i j : V} {φ : V → K} {l : ℤ} {mode : Bool}
    {a n m r : ℕ} {d : Fin a → V} {e : Fin n → V} {γ : V → Fin a}
    {X Y : Info V K} {p : Place a n m} {z y z₀ : State a K}

variable {Z : Sparse.Patch (Fin n) K r} {t : Fin r → Fin n} {π : Fin n → Fin r}
    {w : Fin n → ℕ} {o : Local.Desk K} {E : ℕ}

abbrev Linked (mode : Bool) (P : Input V K) (C D : V → Prop) (d : Fin a → V)
    (γ : V → Fin a) (e : Fin n → V) (x : Bed V K) (h : V) (φ : V → K)
    (L : Matrix V V K) (p : Place a n m) (z : State a K) :=
  Probe.Linked mode P C D d e x h φ L (snap d γ z) p z

abbrev Traced (p : Place a n m) (Z : Sparse.Patch (Fin n) K r)
    (t : Fin r → Fin n) (z y : State a K) :=
  Write.Filled z y p.mark (Cross.desired z p.mark t Z p.root) (Cross.age Z p.root)

def Valid (p : Place a n m) (Z : Sparse.Patch (Fin n) K r)
    (t : Fin r → Fin n) (X : Info V K) (x : Bed V K) (e : Fin n → V)
    (φ : V → K) (w : Fin n → ℕ) :=
  Z.Ready (p.slots X e) p.heavy p.root w (X.contact x e) (X.probe x e p.root φ) t

namespace Linked
variable (u : Linked mode P C D d γ e x h φ L p z)
include u

theorem sound (v : Valid p Z t (snap d γ z) x e φ w) (l : Function.LeftInverse π t) :
    Cross.Sound z p.mark t π Z (p.slots (snap d γ z) e) p.heavy p.root w
      ((snap d γ z).contact x e) ((snap d γ z).probe x e p.root φ) := by
  refine ⟨u.total,v,l,u.loc.inj u.inner,?_,?_⟩
  · intro i j a
    have b := (u.ready.blocks u.inner (u.loc.frame _) a).1
    rw [Cross.slot]
    apply Bool.eq_false_iff.mpr
    rw [Ne,u.memory.mem,u.loc.table,u.loc.table]
    exact b
  intro i b j c
  rw [Cross.old,u.loc.rows u.memory]
  exact u.ready.side u.inner (u.loc.frame _) u.loc.fixed b c

theorem off (v : Grid D d γ) (g : Traced p Z t z y) : Contained C (snap d γ y) := by
  apply v.contained _ u.inside
  intro i j a b
  have k : ∀ q, p.mark q ≠ j :=
    fun q m => b ((congrArg d m).symm ▸ u.loc.table q ▸ u.inner.mem q)
  have r := g.cell i j (Or.inr k)
  have l := u.ready.off _ a _ b
  rw [←(v.model z).mem] at l
  simp only [Write.atCell,Prod.mk.injEq] at r
  rw [r.1,r.2]
  refine ⟨Bool.eq_false_iff.mpr l.1,?_⟩
  rw [u.memory.rows]
  exact l.2.2.2

end Linked

end Atlas

end
end FastLDMI.TS2
