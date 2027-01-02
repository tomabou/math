import NR15.Flag.SwallowContour
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Vessel.Win
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR15.Run
open NR15.Tier Finset Module NR15.Flag.Numerical NR15.Flag.Ordered
open NR53.Phys.Drain NR53.Skew NR53.Wedge.Recover NR53.Branched.Rescan.Period
open NR53.Skew.Hubs NR53.Wedge
open Station.Menu Ridge
open Fold (Slot Body Child)
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {N m n t i j k l h o L S R : ℕ}
    {x : Cabinet F} 
    {q q₀ q₁ z r : Slot x}
    {s : Fin N → ℤ} {v : Fin N → F} {c d : Bool}
    {δ : ℝ} {C : Relay.Solver F}

variable {e : Scene F N m x} {a₀ : Fin N}

variable {u : Launch e q} {a : Receipt e q} {d₀ : Contour e}
    {M M' : Ramp.Rack.ListAt} {G : Grid F}


namespace Scene
variable (e)
def shelf (M : Ramp.Rack.ListAt) := Flock.census N x e.ξ e.code M
def fee (q : Slot x) := Liner.rate e.K e.R e.h e.S e.p q
end Scene

structure Good (e : Scene F N m x) (P : Mix.Reg F N) (M₀ : Mix.Shelf) : Prop where
  length : ∀ c, (Mix.get M₀ c).1 ≤ e.S*Cloth.width e.K e.R c
  orderly : Mix.Orderly M₀
  indexed : Mix.Indexed M₀ P
  valid : Mix.consistent P

namespace Contour
variable (m₀ : d₀.describes n M)
include m₀
theorem describes.room : ∀ c, (Mix.get (e.shelf M) c).1 + 2*Cloth.width e.K e.R c ≤
    e.S*Cloth.width e.K e.R c := Flock.Trunk.room m₀ e.fit
theorem describes.good : Good e (d₀.lot n) (e.shelf M) :=
  ⟨fun c => (Nat.le_add_right _ _).trans (m₀.room c),Mix.union_orderly,
    Flock.Trunk.indexed m₀ e.fit e.keys,
    e.keys.consistent (fun r v _ => Flock.Trunk.secure m₀ r v)⟩

theorem describes.paid (q : Slot x) (c : Bool) :
    Flock.lands (Flock.labels N x e.ξ e.code) c +
      Mix.tally (Ramp.Rack.batch (M,0,extentCount x) c) ≤ e.fee q := by
  have h := Flock.Trunk.tally m₀ e.fit c
  have y : Flock.lands (Flock.labels N x e.ξ e.code) c ≤ Cloth.width e.K e.R c := by
    cases c
    · exact e.fit.dim
    exact (min_le_right _ _).trans e.fit.size
  have z : Cloth.width e.K e.R c ≤ e.K := e.fit.rate c
  exact Liner.scans e.env.means ((show _ ≤ e.S*Cloth.width e.K e.R c by omega).trans
    ((Nat.mul_le_mul_left _ z).trans (Nat.le_mul_of_pos_left _ (by decide))))
end Contour

namespace Launch
variable (u)
def cover (M₀ : Mix.Shelf) (G : Grid F) :=
  Mix.Relabel.copy M₀ (Mix.armShelf u.seed.packet) u.mark G
def tray (M₀ : Mix.Shelf) := Mix.union M₀ (Mix.armShelf u.seed.packet)
def gates (t : ℕ) (M₀ : Mix.Shelf) (G : Grid F) :=
  if t = 0 then (u.tray M₀,u.cover M₀ G) else (M₀,G)
theorem clear : Mix.Away (u.Q ⊔ fieldRows e.s e.ξ u.Y) (Mix.armShelf u.seed.packet) := by
  intro c i v y d h
  have k := keeper (u.owns (Mix.all_wanted ((Mix.armShelf_mem _).mp h)))
  rcases y with z|⟨a,_,rfl,_⟩
  · exact u.ready.clean.quiet _ _ _ z k
  exact e.keys.key_safe a k

theorem length {M₀ : Mix.Shelf} (m₀ : ∀ c, (Mix.get M₀ c).1 + 2*Cloth.width e.K e.R c ≤
    e.S*Cloth.width e.K e.R c) (c : Bool) :
    (Mix.get (u.tray M₀) c).1 ≤ e.S*Cloth.width e.K e.R c := by
  have a := e.env.enclose u.ready (e.first q) u.skiff
  have b := u.skiff.ready.pool e.env.dye a c
  refine (Ramp.Pocket.joined _ _ c).trans (le_trans ?_ (m₀ c))
  rw [Ramp.Pocket.arm]
  exact Nat.add_le_add_left (b.trans ((local_width e.fit.dim e.fit.size e.p q c).trans
    (Nat.le_mul_of_pos_left _ (by decide)))) _
end Launch

def load (d₀ : Contour e) (u : Launch e q) :=
  if d₀.t q = 0 then d₀.lot (e.room q) ⊔ cargo e.E u.seed else d₀.lot (e.room q)

namespace Ready
variable (g : Ready d₀ u)
include g
theorem guests : u.Q ≤ d₀.lot (e.room q) := g.guest.le.trans (d₀.guests q (.inl rfl))
theorem after : u.Q ≤ d₀.lot (e.room q+1) := g.guest.le.trans (d₀.guests q (.inr rfl))

theorem seat : d₀.lot (e.room q) ≤ load d₀ u := by
  unfold load
  split
  · exact le_sup_left
  exact le_rfl

variable (m₀ : d₀.describes (e.room q) M) (base : d₀.t q = 0 → d₀.C q = ⊥)
include m₀ base

theorem away (h : d₀.t q = 0) :
    Mix.Away (d₀.lot (e.room q)) (Mix.armShelf u.seed.packet) := by
  intro c i v y d l
  have k := u.owns (Mix.all_wanted ((Mix.armShelf_mem _).mp l))
  rcases y with (y|⟨r,w,_,y⟩)|⟨a,_,rfl,_⟩
  · exact e.keys.raw_safe y (keeper k)
  · obtain rfl := e.keys.separate w g.root
      ((Flock.Trunk.secure m₀ _ w).names _ _ _ y) k
    rw [d₀.open_now,base h] at y
    exact y
  exact e.keys.key_safe a (keeper k)

theorem available : Good e (load d₀ u) (u.gates (d₀.t q) (e.shelf M) G).1 := by
  unfold load Launch.gates
  split
  · rename_i h
    exact ⟨u.length m₀.room,Mix.union_orderly,
      extended (g.away m₀ base h) m₀.good.indexed m₀.good.valid,
      combined (g.away m₀ base h) m₀.good.valid⟩
  exact m₀.good

theorem covered (h : d₀.valid (e.room q) G) :
    Mix.Covers e.form (load d₀ u) (load d₀ u) (u.gates (d₀.t q) (e.shelf M) G).2 := by
  unfold load Launch.gates
  split
  · rename_i t
    exact old_grid u.skiff (g.away m₀ base t) m₀.good.indexed
      (extended (g.away m₀ base t) m₀.good.indexed m₀.good.valid) g.guests h
  exact h
end Ready
end NR15.Flag.Aux.Vessel.Win
