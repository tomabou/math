import NR15.Flag.Transfer
import NR15.Flag.BayEcho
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


namespace Change

def past (x₂ x : Cabinet F) (evt : Log) (v₂ : Sweep.Output F) : Sweep.Past F :=
  (create x₂ x evt,evt.1,Flock.lineage (index x₂),v₂.1.2.2.2)

def left (e₂ : Scene F N₂ m₂ x₂) (evt : Log) (q₂ : Slot x₂) :=
  time e₂.p q₂ (cut e₂.p evt q₂)

def origins (e₂ : Scene F N₂ m₂ x₂) (e : Scene F N m x) (evt : Log) (α : Fin N₂ → Fin N)
    (q : Slot x) (q₂ : Slot x₂) :=
  root e₂.p q₂ ∧ Ridge.paired e₂.p e.p evt α q₂ q

variable (g : Change e₂ e evt hits α π)
  (r₀ : root e₂.p q₂) (r₁ : root e.p q)
  (p₀ : Ridge.paired e₂.p e.p evt α q₂ q)
  (c₂ : Complete e₂.p) (c₁ : Complete e.p)
include g

theorem old_cache : Flock.Cache e₂.p (cut e₂.p evt) :=
  Flock.eraseCache e₂.p e₂.env.inc g.kept
theorem new_cache : Flock.Cache e.p (priorB e₂ e evt α) :=
  Flock.createCache e₂.p e.p e₂.env.inc g.kept

theorem before (l : 0 < priorB e₂ e evt α q) : ∃ q₂, origins e₂ e evt α q q₂ :=
  from_base e₂.p e.p e₂.env.inc g.kept l

include c₂ c₁ in
theorem lengths (q : Slot x) (v₂ : Sweep.Output F) :
    priorB e₂ e evt α q = (past x₂ x evt v₂).1.2 q.val :=
  (created e₂.p e.p e₂.env.inc g.kept c₂ c₁ q).symm

include r₀ p₀
include c₂ c₁ in
theorem old_record (D₂ : Ledger e₂ v₂) :
    known (past x₂ x evt v₂) q = (D₂.book q₂ r₀).w.2 := by
  change (v₂.1.2.2.2 (Flock.lineage (index x₂)
    ((create x₂ x evt).1 ((index x).2.2.2 q.val 0) - 1))).2.2.2 = _
  rw [Ridge.read (Nat.zero_le (pos e.p q)),
    (Ridge.reverse e₂.p e.p e₂.env.inc g.kept c₂ c₁).mpr p₀,
    Nat.add_sub_cancel,Flock.first_cell r₀,(D₂.published q₂ r₀).state]
  rfl

theorem unique (h : origins e₂ e evt α q j₂) : j₂ = q₂ :=
  paired_other e₂.p e.p e₂.env.inc g.kept h.1 r₀ h.2 p₀

include r₁
theorem length : cut e₂.p evt q₂ = priorB e₂ e evt α q :=
  equal_length e₂.p e.p e₂.env.inc g.kept r₀ r₁ p₀
theorem elapsed : left e₂ evt q₂ = startAt e₂ e evt α q :=
  lifted_time e₂.p e.p e₂.env.inc g.kept r₀ r₁ p₀
theorem positive : 0 < startAt e₂ e evt α q :=
  (common_span e₂.env r₁ r₀ p₀ g.kept).1

theorem last : Lift e₂.p e.p evt α (Ridge.cell e₂.p q₂ (cut e₂.p evt q₂ - 1))
    (Ridge.cell e.p q (priorB e₂ e evt α q - 1)) := by
  have pos : 0 < cut e₂.p evt q₂ := by
    have h := g.positive r₀ r₁ p₀
    rw [← g.elapsed r₀ r₁ p₀,left] at h
    by_contra! f
    rw [Nat.eq_zero_of_le_zero f,(regular _ _).start] at h
    exact (lt_irrefl _ h)
  rw [← g.length r₀ r₁ p₀]
  exact retention e₂.p e.p e₂.env.inc g.kept r₀ r₁ p₀ (by omega)

theorem footprint : (Flock.footprint e₂.p q₂ (cut e₂.p evt q₂)).image α =
    Flock.footprint e.p q (priorB e₂ e evt α q) := by
  have m := (g.last r₀ r₁ p₀).body e₂.p e.p e₂.env.inc g.kept
  rw [← g.length r₀ r₁ p₀] at m ⊢
  simp only [Flock.footprint]
  split
  · simp
  exact m

theorem alive (i : Fin N₂) (b : i ∈ Flock.footprint e₂.p q₂ (cut e₂.p evt q₂)) :
    Aux.survives x₂ evt i := by
  have h := (g.last r₀ r₁ p₀)
  unfold Flock.footprint at b
  split at b
  · simp at b
  exact h.survives e₂.p e.p e₂.env.inc g.kept b
end Change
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
def image (π : (Fin N₂ → F) →ₗ[F] (Fin N → F)) (Q : Mix.Reg F N₂) : Mix.Reg F N :=
  fun c i v => ∃ w, Q c i w ∧ π w = v

def sendRow (x₂ : Cabinet F) (evt : Log) (α : Fin N₂ → Fin N)
    (π : (Fin N₂ → F) →ₗ[F] (Fin N → F)) (Y : Fin N₂ → Fin N₂ → F)
    (j : Fin N) : Fin N → F :=
  if h : ∃ i, Aux.survives x₂ evt i ∧ α i = j then π (Y h.choose) else 0

variable (g : Change e₂ e evt hits α π)
    (D : Ledger e₂ v₂)
    (r₀ : root e₂.p q₂) (r₁ : root e.p q)
    (p₀ : Ridge.paired e₂.p e.p evt α q₂ q)

def retain (g : Change e₂ e evt hits α π) (D : Ledger e₂ v₂) : Contour e :=
  ⟨priorB e₂ e evt α,g.new_cache,
    (fun q => if h : ∃ j, origins e₂ e evt α q j then
      sendRow x₂ evt α π (D.W (cut e₂.p evt) h.choose) else 0),
    (fun q => if h : ∃ j, origins e₂ e evt α q j then
      image π (D.cells (cut e₂.p evt) h.choose) else ⊥),0,fun _ => ⊥⟩

include g
theorem sent (Y : Fin N₂ → Fin N₂ → F) (i : Fin N₂) (s : Aux.survives x₂ evt i) :
    sendRow x₂ evt α π Y (α i) = π (Y i) := by
  have h : ∃ j, Aux.survives x₂ evt j ∧ α j = α i := ⟨i,s,rfl⟩
  rw [sendRow,dite_eq_left h,g.kept.injective h.choose_spec.1 s h.choose_spec.2]

theorem vacant (r : root e.p q) (z : priorB e₂ e evt α q = 0) :
    Vacant (g.retain D) q := by
  have y : ¬∃ j, origins e₂ e evt α q j := by
    rintro ⟨j,h,u⟩
    have t := g.positive h r u
    rw [startAt,z,(regular _ _).start] at t
    exact (lt_irrefl _ t)
  exact ⟨z,dite_eq_right y⟩

include r₀ p₀
theorem storage :
    (g.retain D).C q = image π (D.cells (cut e₂.p evt) q₂) := by
  have y : ∃ j, origins e₂ e evt α q j := ⟨q₂,r₀,p₀⟩
  dsimp only [retain]
  rw [dite_eq_left y,g.unique r₀ p₀ y.choose_spec]

theorem lanes (i : Fin N₂) (h : Aux.survives x₂ evt i) :
    (g.retain D).W q (α i) = π (D.W (cut e₂.p evt) q₂ i) := by
  have y : ∃ j, origins e₂ e evt α q j := ⟨q₂,r₀,p₀⟩
  dsimp only [retain]
  rw [dite_eq_left y,g.unique r₀ p₀ y.choose_spec,g.sent _ _ h]

include r₁
theorem old_area :
    ((D.book q₂ r₀).T (startAt e₂ e evt α q)).chart.dom =
      ↑(Flock.footprint e₂.p q₂ (cut e₂.p evt q₂)) := by
  have j := g.positive r₀ r₁ p₀
  have h := g.elapsed r₀ r₁ p₀
  have k : 0 < cut e₂.p evt q₂ := by
    by_contra! m
    rw [← h,left,Nat.eq_zero_of_le_zero m,(regular _ _).start] at j
    exact (lt_irrefl _ j)
  have u := D.book q₂ r₀
  have l : startAt e₂ e evt α q ≤ e₂.len q₂ :=
    h.ge.trans ((regular _ _).mono (bound_cut _ _ _) le_rfl)
  rw [Receipt.region_at _ j l,Flock.foot (e₂.env.rota u.u.ready).linked (bound_cut _ _ _) k]
  rw [← h];rfl

theorem matching {T : Mem (Station.Node F N)}
    (m : Warm.Range x₂ evt α π (D.book q₂ r₀).T T (startAt e₂ e evt α q)) :
    (g.retain D).C q = cabinet T (startAt e₂ e evt α q) ∧
    ∀ i ∈ Flock.footprint e.p q (priorB e₂ e evt α q),
      (g.retain D).W q i = rowsAt T (startAt e₂ e evt α q) i := by
  have t := g.elapsed r₀ r₁ p₀
  have l : time e₂.p q₂ (cut e₂.p evt q₂) = startAt e₂ e evt α q := t
  constructor
  · rw [g.storage D r₀ p₀,Ledger.cells,dite_eq_left r₀,l,ite_eq_right (g.positive r₀ r₁ p₀).ne']
    ext c i v
    exact (m.stable c i v).symm
  rw [← g.footprint r₀ r₁ p₀]
  intro i h
  obtain ⟨j,b,rfl⟩ := mem_image.mp h
  rw [g.lanes D r₀ p₀ _ (g.alive r₀ r₁ p₀ j b),Ledger.W,dite_eq_left r₀,l]
  exact (m.value j (by rw [g.old_area D r₀ r₁ p₀];exact b)).symm
end Change
end NR15.Flag.Aux.Vessel.Win
