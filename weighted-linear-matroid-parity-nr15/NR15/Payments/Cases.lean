import NR15.Payments.Core
import NR15.Ages.Reseed
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Payments


open NR53 NR53.Snapshot NR15.Digit NR15.Flag NR15.Flag.Tail NR15.Mid
open NR15.Tier.Study (span radius radius_bound)
open Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {t : Stage F} {n d q k j f m h : ℕ} {u : Port.Data F} {x : Digit.Frame F}
  {V W : t.Snapshot} {X Y : Selection t.pairs} {S₀ : Selection t.rows}
open NR15.Spine
variable {i : ℕ} {Z S : Type}
open NR15.Ages NR15.Tenure NR15.Boundary
variable {l a w p D : ℕ} {c c' : Mem ℕ} {U : t.Snapshot}
local notation "R" => radius t
local notation "cube" => radius t * radius t * radius t


variable {z y : Sheet t}

theorem before (m : Same t z.view W) (b : W.valid t.array.matrix t.charge) (g : z.ok n p d)
    (pp : 0 < p) (small : D < d) (power : R ≤ p^d)
    (late : d ≤ latest p z.clocks d + D) (h : Bill t n f p d D (new t W) y q) :
    Bill t n f p d D z y (cube+q) := by
  obtain ⟨_,e⟩ := reseed g.1 m b pp small power late f z.shown
  obtain ⟨a,x,r⟩ := h.step
  refine ⟨h.ok,a,before_commit m b x,?_⟩
  change cube + (new t W).value n f p d D ≤ z.value n f p d D at e
  omega

theorem special (g : z.ok n p d) (a : Drop t z.view W) (D f : ℕ) :
    Bill t n f p d D z (new t W) (cube) := by
  obtain ⟨v,h⟩ := shrink g.1 a z.shown f p d D z.clocks
  exact ⟨⟨v,fun _ _ => Nat.zero_le _⟩,_,Ages.individual a,h⟩

theorem next (g : z.ok n p d) (b : z.wide)
    (u : Advance t n f z.view z.shown W Y k l q) (c₀ : Fresh p d c')
    (r : Spent R (side R z.start) p d D q l z.clocks c') (keep : z.age + 1 ≤ z.start/4) :
    Bill t n f p d D z (z.later W Y c') (daily t z.start k l q z.view) :=
  ⟨⟨g.1.more u keep,c₀⟩,_,u.history,fund g.1 b u r⟩

theorem end_period (g : z.ok n p d) (b : z.wide)
    (u : Advance t n f z.view z.shown W Y k l q)
    (r : Spent R (side R z.start) p d D q l z.clocks c') (last : z.start/4 < z.age+1)
    (m : Same t W U) (v : U.valid t.array.matrix t.charge) :
    Bill t n f p d D z (new t U) (daily t z.start k l q z.view + cube) := by
  have tk := after_commit u.history m v
  have e := g.1.past.step tk (le_refl _)
  have e₀ := g.1.past.step tk (Nat.zero_le _)
  refine ⟨⟨.restart e₀,fun _ _ => Nat.zero_le _⟩,_,tk,?_⟩
  have pos := lt_of_lt_of_le (lt_of_le_of_lt (Nat.zero_le _) b) g.1.down
  have y := restore e pos last f p d D c' Y
  have a := fund g.1 b u r
  have eq : stored t U Y = stored t W Y := by unfold stored;rw [m.live,m.marks]
  unfold Sheet.value new
  dsimp only
  unfold worth Ages.credit at y
  rw [eq] at y
  rw [add_assoc]
  exact (Nat.add_le_add_left y _).trans a


end NR15.Payments
