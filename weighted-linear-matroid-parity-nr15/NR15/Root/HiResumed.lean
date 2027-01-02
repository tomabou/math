import NR15.Root.HiStep
import NR15.Root.HiSeated

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 NR53.Branched Finset NR15.Tier NR15.Tier.Market NR15.Digit NR15.Flag.Aux.Epoch
open scoped Classical

namespace Glide
open NR15.Flag NR53.Forest NR53.Phys NR53.Phys.Uncut
variable {F : Type} [Field F] [DecidableEq F]
  {t : Stage F} {x : Digit.Frame F} {s : Search.Labels} {K W : Grid F} {p : Mouth.Scale}
  {j c b : ℕ} {δ : ℝ} {v : Body F}
local notation "Z" => Station.freshen t x
local notation "U" => Station.gridAt t x
local notation "A" => t.array.matrix
local notation "S" => Snapshot.live (t.read x)
local notation "D" => Snapshot.dual (t.read x)
local notation "B" => Snapshot.chosen (t.read x)
local notation "L" => markedCost t.charge (Snapshot.marks (t.read x))


theorem Stable.higher (a : Stable t x) (e : j ≤ c) : Higher (scale t x j) (scale t Z c) :=
  ⟨rfl,a.rows,Nat.mul_le_mul_left _ (Nat.add_le_add_left e _)⟩

theorem Stable.lower (a : Stable t x) (e : j ≤ c) : load t Z c ≤ load t x j := by
  apply ((a.higher e).cheaper (poles Z)).trans
  unfold load poles
  rw [a.dim]
  exact Nat.mul_le_mul_left _ (Balance.total_le _ (a.by_mass _))

theorem Stable.below (a : Stable t x) (e : j ≤ c) {h u : ℕ} (l : h ≤ u)
    (r : Meter.tall (scale t x j) h (poles x)) :
    Meter.tall (scale t Z c) u (poles Z) := by
  unfold poles
  rw [a.dim]
  intro i
  exact (smaller (a.higher e).height _ i).trans ((a.by_mass _ i).trans ((r i).trans l))

theorem March.replay (a : March t x j K) : March t Z j U.1 :=
  let v := a.rest.legal
  let z := stable v a.place
  ⟨⟨v.stored,a.active.ready,a.active.nonempty,
    Renew.fresh_sums (m:=Chart.renew (Renew.page t x x.1.1) x.2.2)⟩,
   a.marks,a.unique,a.big,z.by_price,z.below le_rfl le_rfl a.tall,
   v.filled (m:=Chart.renew (Renew.page t x x.1.1) x.2.2),a.room⟩

namespace Resting
variable (r : Resting t x j)

include r in
theorem marked : Crest.Marked t Z :=
  ⟨⟨r.legal.stored,Renew.fresh_sums (m:=Chart.renew (Renew.page t x x.1.1) x.2.2),
      r.legal.small (Study.radius_bound t).1 (Study.radius_bound t).2.2,r.prepared⟩,
    r.marks,r.unique⟩

def body (K : Grid F) : Body F := ⟨t,Z,K,j+1,U.2,r.marked⟩

theorem shrinks : (r.body K).load ≤ load t x j := (stable r.legal r.place).lower (Nat.le_succ _)

theorem valid (a : 4194304 ≤ c) (v : Window.Stored (warehouse Z) K) :
    (r.body K).Valid c := by
  have i := stable r.legal r.place
  have q := stable_legal r.legal
  have l : 16 * threshold t j + 2 ≤ 16 * threshold t (j+1) := by unfold threshold;omega
  exact Body.ready a r.room (Mast.clean r.legal)
    (r.legal.pristine (m:=Chart.renew (Renew.page t x x.1.1) x.2.2) (by change 20 * (t.pairs+t.rows) ≤ Study.span t;unfold Study.span;omega))
    (r.legal.rank (m:=Chart.renew (Renew.page t x x.1.1) x.2.2))
    i.by_price (i.below (Nat.le_succ _) l r.tall) v q.1 q.2 (turn_tips t x x.1.1)

end Resting
end Glide
end NR15.Root.High
