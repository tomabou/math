import NR15.Flag.DockOrder
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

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


namespace Dock
def stay (d : Contour e) (i : Fin N) := ∃ q, Flock.holds e.p d.b i q
def arm (d : Contour e) := Flock.pool e.p d.C (fun _ => True)
def line (d : Contour e) : Mix.Reg F N := fun c i v =>
  ∃ j, stay d j ∧ e.uid j = i ∧ Beam.want e.s c j ∧ d.physical 0 j = v
def pack (d : Contour e) := arm d ⊔ line d

theorem columns (d : Contour e) : d.present 0 = d.C := funext fun _ => by
  rw [Contour.present,Flock.lineUp,ite_eq_right (Nat.not_lt_zero _)]
theorem rows (d : Contour e) : d.physical 0 = Flock.paint e.p d.b d.W := by
  have i : Flock.front e.p d.b 0 = d.b := funext fun _ => ite_eq_right (Nat.not_lt_zero _)
  have t : Flock.roll e.p d.Y d.W 0 = d.W := funext fun _ => ite_eq_right (Nat.not_lt_zero _)
  rw [Contour.physical,Flock.imageAt,i,t]

theorem subset (d : Contour e) : pack d ≤ d.lot 0 := by
  rw [Contour.lot,columns]
  rintro c i v (h|⟨j,u,g,m,t⟩)
  · exact .inl (.inr h)
  exact .inr ⟨j,mem_univ _,g,m,t⟩

theorem bare (h : ¬stay d₀ a₀) : d₀.physical 0 a₀ = axis F a₀ := by
  rw [rows]
  exact Flock.bare (fun _ n => h ⟨_,n⟩) _

variable {u' : Fin N → F}
theorem key_high (b : d₀.describes 0 M) (m : arm d₀ c i u') : Zone.span e.K ≤ i := by
  obtain ⟨q,r,_,k⟩ := m
  have l := b.branch q r
  rw [columns] at l
  exact le_of_not_gt fun v => Zone.raw v (keeper (l.names _ _ _ k))

theorem arm_or_line (b : d₀.describes 0 M) (m : pack d₀ c i u')
    (h : i < Zone.span e.K) : line d₀ c i u' :=
  Or.resolve_left m (fun k => h.not_ge (key_high b k))

theorem line_small (l : line d₀ c i u') : i < Zone.span e.K := by
  obtain ⟨j,_,rfl,_⟩ := l
  rw [show e.uid j = Zone.physical e.K j.val from e.env.keys j]
  have h := j.isLt.trans_le e.fit.dim
  unfold Zone.physical Zone.span Scene.K
  omega

theorem arm_only (m : pack d₀ c i u') (h : Zone.span e.K ≤ i) : arm d₀ c i u' :=
  Or.resolve_right m (fun k => (line_small k).not_ge h)

theorem not_raw (b : d₀.describes 0 M) (m : pack d₀ c i u') (j : Fin N) :
    Epoch.raw e.code j.val ≠ i := by
  have w : Epoch.raw e.code j.val < 3*e.K := e.env.bound j
  rcases m with m|⟨a,_,rfl,_⟩
  · have t := key_high b m
    unfold Zone.span at t;omega
  rw [show e.uid a = Zone.physical e.K a.val from e.env.keys a]
  unfold Zone.physical;omega
end Dock
end NR15.Flag.Aux.Vessel.Win

set_option autoImplicit false
set_option linter.unusedSectionVars false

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


namespace Change
variable (g : Change e₂ e evt hits α π) (D : Ledger e₂ v₂)
    {a₁ : Fin N₂} {v₁ : Fin N₂ → F} {v' : Fin N → F}
include g

theorem equal_rank (p₀ : Ridge.paired e₂.p e.p evt α q₂ q) :
    rank e.p q = rank e₂.p q₂ :=
  (Ridge.current (Nat.zero_le _)).1.2.1.trans
    ((p₀.level e₂.p e.p e₂.env.inc g.kept).trans (Ridge.current (Nat.zero_le _)).1.2.1.symm)

theorem old_hold (h : Flock.holds e₂.p (Ridge.cut e₂.p evt) a₁ q₂) :
    Aux.survives x₂ evt a₁ ∧ ∃ q, Ridge.paired e₂.p e.p evt α q₂ q ∧
      Flock.holds e.p (priorB e₂ e evt α) (α a₁) q := by
  have k : 0 < Ridge.cut e₂.p evt q₂ := by
    by_contra! l
    have := h.2
    rw [Nat.eq_zero_of_le_zero l,Flock.vacant] at this
    exact (notMem_empty _ this)
  obtain ⟨q,r,b⟩ := from_cut e₂.p e.p e₂.env.inc g.kept k
  refine ⟨g.alive h.1 r b _ h.2,q,b,r,?_⟩
  rw [← g.footprint h.1 r b]
  exact mem_image_of_mem _ h.2

theorem new_hold (h : Flock.holds e.p (priorB e₂ e evt α) a₀ q) :
    ∃ q₂ i, Ridge.paired e₂.p e.p evt α q₂ q ∧
      Flock.holds e₂.p (Ridge.cut e₂.p evt) i q₂ ∧ α i = a₀ := by
  have k : 0 < priorB e₂ e evt α q := by
    by_contra! l
    have := h.2
    rw [Nat.eq_zero_of_le_zero l,Flock.vacant] at this
    exact (notMem_empty _ this)
  obtain ⟨q₂,r,b⟩ := g.before k
  have t := h.2
  rw [← g.footprint r h.1 b] at t
  obtain ⟨i,l,m⟩ := mem_image.mp t
  exact ⟨q₂,i,b,⟨r,l⟩,m⟩

theorem owner (h : Flock.owns e₂.p (Ridge.cut e₂.p evt) a₁ q₂) :
    ∃ q, Ridge.paired e₂.p e.p evt α q₂ q ∧
      Flock.owns e.p (priorB e₂ e evt α) (α a₁) q := by
  obtain ⟨s,q,b,m⟩ := g.old_hold h.1
  refine ⟨q,b,m,?_⟩
  intro r n
  obtain ⟨z,i,k,l,p⟩ := g.new_hold n
  obtain rfl := g.kept.injective (g.old_hold l).1 s p
  by_contra! t
  have u := Flock.order m.1 n.1
    (Flock.foot_sub (g.new_cache.bound q) m.2) (Flock.foot_sub (g.new_cache.bound r) n.2) t
  rw [g.equal_rank b,g.equal_rank k] at u
  exact (Flock.lower u).not_ge (h.2 _ l)

theorem row (h : Dock.stay (D.keep g.old_cache) a₁) :
    (g.retain D).physical 0 (α a₁) = π ((D.keep g.old_cache).physical 0 a₁) := by
  obtain ⟨r,h⟩ := h
  obtain ⟨z,t⟩ := Flock.occupied h
  obtain ⟨q,b,m⟩ := g.owner t
  rw [Dock.rows,Dock.rows]
  refine (Flock.owner m _).trans ?_
  rw [Flock.owner t]
  exact g.lanes D t.1.1 b a₁ (g.old_hold t.1).1

theorem dark (c : Bool) (i : Fin N₂) (s : Aux.survives x₂ evt i) :
    Beam.want e.s c (α i) ↔ Beam.want e₂.s c i := by
  rw [Beam.want,Beam.want,g.shade _ s]

theorem arms (c : Bool) (i : ℕ) (v : Fin N → F) :
    Dock.arm (g.retain D) c i v ↔
      ∃ w, Dock.arm (D.keep g.old_cache) c i w ∧ π w = v := by
  constructor
  · rintro ⟨q,r,_,h⟩
    by_cases t : 0 < priorB e₂ e evt α q
    · obtain ⟨z,l,b⟩ := g.before t
      rw [g.storage D l b] at h
      obtain ⟨w,k,p⟩ := h
      exact ⟨w,⟨z,l,trivial,k⟩,p⟩
    rw [(g.vacant D r (Nat.eq_zero_of_not_pos t)).2] at h
    exact False.elim h
  rintro ⟨w,⟨z,l,_,k⟩,rfl⟩
  have t : 0 < Ridge.cut e₂.p evt z := by
    by_contra! t
    change D.cells (Ridge.cut e₂.p evt) z c i w at k
    rw [Ledger.cells,dite_eq_left l,Nat.eq_zero_of_le_zero t,(regular _ _).start,
      ite_eq_left rfl] at k
    exact False.elim k
  obtain ⟨q,r,b⟩ := from_cut e₂.p e.p e₂.env.inc g.kept t
  refine ⟨q,r,trivial,?_⟩
  rw [g.storage D l b]
  exact ⟨w,k,rfl⟩
end Change
end NR15.Flag.Aux.Vessel.Win
