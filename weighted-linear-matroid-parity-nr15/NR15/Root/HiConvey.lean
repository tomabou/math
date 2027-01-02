import NR15.Root.HiSaunter
import NR15.Root.HiBind
import NR15.Root.HiSeated
import NR15.Root.HiPatchGrid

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

variable {n : ℕ}
def patch (t : Stage F) (x : Digit.Frame F) (W : Grid F) :=
  Logbook.patched (Renew.page t x x.1.1) W

def mix (x : Digit.Frame F) : Courier.Mix F :=
  Logbook.bitsAt (Digit.width x) (initialArchive (warehouse x)) x.1.2.2.1.2.1

theorem present [NeZero n] (a : Stored t.array.matrix t.charge (t.read x) x)
    (b : Mast.Clean x) (h : Digit.width x = n) (q : Sums x) (p : High.tips x) :
    Logbook.Passport n t.rows t.pairs (warehouse x) x.1.2.2.1.2.1 x.1.2.2.1.2.2 := by
  subst n
  exact Logbook.passport a.full a.ordered rfl q b p

local notation "Σ₀" => scale t x j
local notation "Y" => result t x s (scale t x j)
local notation "Z" => Station.freshen t (result t x s (scale t x j))

set_option maxHeartbeats 1300000 in
theorem convey (a : March t x j K) (h : quick t x = true)
    (q : Mast.Clean x) (m : High.tips x)
    (w : Cedar.Canonical (warehouse x)) (u : Cedar.Unique (warehouse x))
    (r : Resting t Y j) (b : Window.Stored (warehouse Y) W) :
    Window.Stored (warehouse Z) (patch t Y W) ∧
    Linked (Digit.width x) t.pairs x Z (mix Y) := by
  let _ := Crest.width_pos a.active.stored
  have d := a.ride (s:=s) h
  have p := present a.active.stored q rfl a.active.sums m
  have v := r.legal
  have c := v.initial
  have g := Logbook.save (n:=Digit.width x) a.active.stored.full a.active.stored.ordered a.active.sums
    q w u c.full c.ordered v.sums d
  have e : Digit.width Y = Digit.width x := d.size
  have t₀ := stable v r.place
  have z := present v.stored (Mast.clean v) (t₀.dim.trans e)
    (Renew.fresh_sums (m:=Chart.renew (Renew.page t Y (Y).1.1) (Y).2.2)) (turn_tips t Y (Y).1.1)
  have l := Cedar.original a.active.stored.full d.old
  have j₀ : Tight t.array.matrix (markedCost t.charge (t.read Y).marks) (t.read Y).dual
      (t.read Y).chosen (t.read Y).live (t.read Y).chosen (t.read Y).live := v.changes
  have y₀ := Renew.masks t (Y).1.1
  refine ⟨Logbook.post_grid c.full c.ordered y₀ j₀ v.sums b d.size g.guide l g.age,?_⟩
  unfold mix
  rw [e]
  exact Logbook.relay p c.full y₀ j₀ l rfl z d g

end Glide
end NR15.Root.High
