import FastLDMI.TS2.Atlas.Pair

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

variable {u : Linked mode P C D d γ e x h φ L p z}

namespace Linked
variable (u : Linked mode P C D d γ e x h φ L p z)
include u

theorem grade (v : Grid D d γ) (g : Traced p Z t z y) :
    (snap d γ y).grade.submatrix e e =
      extendRows p.root ((snap d γ z).grade.submatrix e e) (Z.result t p.root) := by
  rw [←u.loc.rows (v.model y),←u.loc.rows u.memory]
  ext i j
  exact congrArg Prod.fst (g.cell_on i j)

theorem pick (v : Grid D d γ) (g : Traced p Z t z y) (i j : Fin n) :
    e j ∈ (snap d γ y).output (e i) ↔
      i ≠ p.root ∧ ∃ r ∈ (Z.result t p.root).pick i, e j ∈ (snap d γ z).output (e r) := by
  have c := congrArg Prod.snd (g.cell_on i j)
  have b (z : State a K) (i j : Fin n) :
      z.pick (p.mark i) (p.mark j) = true ↔ e j ∈ (snap d γ z).output (e i) := by
    rw [(v.model z).mem,u.loc.table,u.loc.table]
  rw [←b,show y.pick (p.mark i) (p.mark j) = _ from c,Cross.desired_snd]
  simp only [Cross.member,Cross.slot,b,Sparse.Patch.result]

theorem mark (v : Grid D d γ) (g : Traced p Z t z y) :
    Stamp (snap d γ z) (snap d γ y) e p.root (Z.result t p.root) := by
  refine ⟨rfl,?_,u.grade v g,u.pick v g⟩
  intro i
  rw [←u.loc.table,←(v.model y).age,g.age_on]
  rfl

theorem step (v : Grid D d γ) (g : Traced p Z t z y)
    (b : Branch P C h q M l φ x L) (a : Alt P.mat) (c : Honest P)
    (f : Valid p Z t (snap d γ z) x e φ w)
    (w₀ : Local.allowed mode (p.slots (snap d γ z) e) w) :
    Solved mode P C h q M (snap d γ y) := by
  cases mode
  · exact Ordinary.solve (u.mark v g) u.ready b u.inner u.loc.root (u.loc.frame _)
      (Direct.chosen f.done u.total f.ranks) a c (u.off v g)
  exact Glue.solve (u.mark v g) u.ready b u.inner u.loc.root (u.loc.frame _)
    (f.ordered w₀) a c (u.off v g)

end Linked

end Atlas

end
end FastLDMI.TS2
