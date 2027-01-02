import NR15.Root.HiConvey
import NR15.Root.HiResumed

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
open NR15.Flag.Aux
variable {I : Type*} {l k : ℕ}


structure Advances (u : Signal F c) (w : Body F) : Prop where
  stage : w.t = u.t
  clock : w.j = u.v.j + 1
  out : w.Valid c
  shift : Summit.Shift u.t (u.t.read u.x) (u.t.read w.x) (limit u.t u.x)
  cost : w.load ≤ u.v.load + penalty (10*wide u.t*u.t.rows)

def Compatible (u : Signal F c) (w : Body F) (m : Courier.Mix F) :=
  Advances u w ∧ ∃ a : Epoch.Change u.v.d w.d, Covers a m

variable (u : Signal F c)
local notation "Σ₀" => scale (Signal.t u) (Signal.x u) (Body.j (Signal.v u))
local notation "Y" => result (Signal.t u) (Signal.x u) s Σ₀
local notation "Z" => Station.freshen (Signal.t u) (Signal.x u)
local notation "B" => Station.gridAt (Signal.t u) (Signal.x u)
local notation "R" => result (Signal.t u) Z s Σ₀

theorem receive (z : Digit.Frame F) (W : Grid F) (a : 4194304 ≤ c)
    (r : Resting u.t z u.v.j)
    (g : Summit.Shift u.t (u.t.read u.x) (u.t.read z) (limit u.t u.x))
    (l : load u.t z u.v.j ≤ u.v.load + penalty (10*wide u.t*u.t.rows))
    (w : Window.Stored (warehouse (Station.freshen u.t z)) W) :
    Advances u (r.body W) :=
  ⟨rfl,rfl,r.valid a w,g,r.shrinks.trans l⟩

theorem matched (z : Digit.Frame F) (W : Grid F) (a : 4194304 ≤ c)
    (r : Resting u.t z u.v.j)
    (g : Summit.Shift u.t (u.t.read u.x) (u.t.read z) (limit u.t u.x))
    (l : load u.t z u.v.j ≤ u.v.load + penalty (10*wide u.t*u.t.rows))
    (w : Window.Stored (warehouse (Station.freshen u.t z)) W)
    (m : Linked (Digit.width u.x) u.t.pairs u.x (Station.freshen u.t z) (mix z)) :
    Compatible u (r.body W) (mix z) :=
  ⟨receive u z W a r g l w,linked (v:=u.v) (w:=r.body W) rfl m⟩

theorem regular (a : 4194304 ≤ c) (h : quick u.t u.x = true)
    (f : Final u.t u.x s Σ₀ u.v.K W) :
    let r := (u.march.progress f).2.1
    Compatible u (r.body (patch u.t Y W)) (mix Y) := by
  let p := (u.march.progress f).2.1
  let g := (u.march.progress f).1
  let e := (u.march.progress f).2.2
  obtain ⟨b,w⟩ := convey u.march h u.valid.clean u.valid.tips u.valid.canonical u.valid.distinct p f.grid
  exact matched u Y (patch u.t Y W) a p g e b w

theorem first_scale : scale u.t Z u.v.j = Σ₀ :=
  Prod.ext rfl (Prod.ext (stable u.march.rest.legal u.march.place).rows rfl)

theorem follows (f : Final u.t Z s Σ₀ (B).1 W) :
    Summit.Shift u.t (u.t.read u.x) (u.t.read R) (limit u.t u.x) ∧
    Resting u.t R u.v.j ∧ load u.t R u.v.j ≤ u.v.load + penalty (10*wide u.t*u.t.rows) := by
  rw [←first_scale] at f ⊢
  obtain ⟨a,b,e⟩ := u.march.replay.progress f
  exact ⟨a,b,e.trans (Nat.add_le_add_right
    ((stable u.march.rest.legal u.march.place).lower (le_refl u.v.j)) _)⟩

theorem filled (z : Digit.Frame F) (a : 4194304 ≤ c) (r : Resting u.t z u.v.j)
    (g : Summit.Shift u.t (u.t.read u.x) (u.t.read z) (limit u.t u.x))
    (l : load u.t z u.v.j ≤ u.v.load + penalty (10*wide u.t*u.t.rows)) :
    Advances u (r.body (Station.gridAt u.t z).1) :=
  receive u z _ a r g l (r.legal.filled (m:=Chart.renew (Renew.page u.t z z.1.1) z.2.2))

theorem generous (a : 4194304 ≤ c) (f : Final u.t Z s Σ₀ (B).1 W) :
    let r := (follows u f).2.1
    Advances u (r.body (Station.gridAt u.t R).1) := by
  let p := (follows u f).2.1
  let g := (follows u f).1
  let e := (follows u f).2.2
  exact filled u R a p g e

end Glide
end NR15.Root.High

