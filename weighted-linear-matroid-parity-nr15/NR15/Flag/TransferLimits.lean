import NR15.Flag.TransferBelow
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
    {N m n t i j k l o L S R : ℕ}
    {x : Cabinet F} 
    {q q₀ q₁ z r : Slot x}
    {s : Fin N → ℤ}  {c d : Bool}
    {δ : ℝ} {C : Relay.Solver F}

variable {e : Scene F N m x} {a₀ : Fin N}

variable {u : Launch e q} {a : Receipt e q} {d₀ : Contour e}
    {M M' : Ramp.Rack.ListAt} {G : Grid F}

variable {v₀ : Dossier F} {Z₀ : TagTree.Array}
  {P : ∀ q, Receipt e q → Prop}

variable {prior : Sweep.Past F} {v y : Sweep.Output F} {p : Sweep.Route F}
  {w : ℝ}

variable {N₂ m₂ : ℕ} {x₂ : Cabinet F} {e₂ : Scene F N₂ m₂ x₂}
    {q₂ j₂ r₂ z₂ : Slot x₂} {α : Fin N₂ → Fin N}
    {π : (Fin N₂ → F) →ₗ[F] (Fin N → F)} {evt : Log} {hits : Set (Fin N₂)}
    {v₂ : Sweep.Output F} {D₂ : Ledger e₂ v₂}
    {a₂ : Receipt e₂ q₂}


namespace Receipt
variable (a)
theorem centered (u : under e.p q q₀) : under e.p q₀ (e.center q) := by
  have b := (e.first q).sub
  apply (u.time_iff b).mp
  have y := (e.first q).time
  change 0 = time e.p (e.center q) (pos e.p (e.center q)) + 0 at y
  have k : pos e.p (e.center q) = 0 := by
    by_contra! z
    have l := Nat.pos_of_ne_zero z
    have t := regular e.p (e.center q)
    have m := (t.start.symm.trans_lt (t.inc 0 (Nat.succ_pos _))).trans_le
       (t.mono l (Nat.le_succ _))
    omega
  exact k.trans_le (Nat.zero_le _)

theorem first_size (u : under e.p q q₀) (c : Bool) :
    #(Bundle.pool (a.T 0).list c) ≤ 2*Ridge.rows e.p q₀ c := by
  have b : Level.cell x a.u.seed.level a.u.seed.pivot ⊆ ↑(Body e.p q₀) :=
    fun _ m => (centered u).2.2 (Fold.shrink _ _ (e.env.seed_core a.u.ready (e.first q) a.u.skiff m))
  rw [a.done.past _ (Nat.zero_le _)]
  change #(Bundle.pool (a.X 0).packet c) ≤ _
  rw [a.done.seed]
  exact (a.u.skiff.ready.pool e.env.dye b c).trans (by omega)

theorem compact (u : under e.p q q₀) (h : t ≤ Ridge.finish e.p q₀) (c : Bool) :
    Weave.limit (Station.Node.list ∘ a.T) c (Station.effort a.D c) 0 t ≤
      (18*e.J+2)*Ridge.rows e.p q₀ c := by
  have y := (a.done.course.stored (e.nonempty q)).limits
  rw [Nat.add_mul,Nat.add_comm (18*e.J*_)]
  refine Nat.add_le_add (a.first_size u c)
    (Ridge.allowance (show 0+t ≤ Ridge.finish e.p q₀ by omega) ?_)
  intro j v
  obtain ⟨r,d,b⟩ := exists_beat (v.trans_le h)
  have b' : Beat e.p q r d j := ⟨u.trans b.sub,b.openAt,b.time⟩
  rw [zero_add]
  have m := y.prices _ b'.bound c
  rw [b.time,located b'.sub b.quota] at m
  rw [b.time,located b.sub b.quota]
  exact m

theorem first_names :
    Crossing.support a.u.seed.packet false ⊆ keepers e.K e.p e.stamp (e.center q) := by
  intro i g
  obtain ⟨j,v,_,rfl⟩ := Bundle.mem_pool.mp g
  have d := a.u.skiff.ready.low ⟨j,v.trans_eq a.u.skiff.ready.stores.len⟩
  change Bundle.name a.u.seed.packet j < a.u.seed.limit at d
  rw [a.u.skiff.bound] at d
  refine ⟨_,under.self _ _,?_,?_⟩
  · rw [a.u.skiff.copied j v];exact Nat.le_add_right _ _
  apply d.trans_le
  change Zone.openAt e.K (address e.K e.p e.stamp (e.center q)) ≤
    Zone.endAt e.K (address e.K e.p e.stamp (e.center q))
  unfold Zone.openAt Zone.endAt Zone.span Zone.start Zone.mark
  omega
end Receipt

namespace Change
variable (g : Change e₂ e evt hits α π)
    (r₀ : root e₂.p q₂) (r₁ : root e.p q)
    (p₀ : Ridge.paired e₂.p e.p evt α q₂ q)
include g
theorem keepers_on (t : Lift e₂.p e.p evt α j₂ q₀) :
    keepers e₂.K e₂.p e₂.stamp j₂ ⊆ keepers e.K e.p e.stamp q₀ := by
  rintro i ⟨r,u,v⟩
  obtain ⟨z,b,h⟩ := g.below_old t u
  refine ⟨z,b,?_⟩
  have w : e.K = e₂.K := g.leg.room
  rw [address,w,g.dates _ _ h,h.level e₂.p e.p e₂.env.inc g.kept]
  exact v

include r₀ r₁ p₀
theorem labels (a₂ : Receipt e₂ q₂) (m : i ≤ left e₂ evt q₂) :
    Crossing.support (a₂.T i).list false ⊆ keepers e.K e.p e.stamp q := by
  have y := (g.old_cache.bound q₂)
  have v : i ≤ e₂.len q₂ := m.trans ((regular e₂.p q₂).mono y le_rfl)
  rw [a₂.done.past _ v]
  change Crossing.support (a₂.X i).packet false ⊆ _
  rw [g.elapsed r₀ r₁ p₀] at m
  cases i with
  | zero =>
    obtain ⟨r,z,d,w,h,f⟩ := concurrent e₂.p e.p e₂.env.inc g.kept r₀ r₁ p₀
      (g.positive r₀ r₁ p₀)
    obtain ⟨rfl,_⟩ := w.unique (e₂.first q₂)
    rw [a₂.done.seed]
    exact fun _ k => keepers_mono f.sub (g.keepers_on h (a₂.first_names k))
  | succ i =>
    obtain ⟨r,z,d,w,h,f⟩ := concurrent e₂.p e.p e₂.env.inc g.kept r₀ r₁ p₀
      (show i < startAt e₂ e evt α q from m)
    obtain ⟨_,_,_,l,_⟩ := a₂.done.log.saved i v _ _ w
    obtain ⟨_,a⟩ := l.result
    exact fun _ k => keepers_mono f.sub (g.keepers_on h (a.names k))

end Change
end NR15.Flag.Aux.Vessel.Win
