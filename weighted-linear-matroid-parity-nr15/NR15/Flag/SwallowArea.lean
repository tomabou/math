import NR15.Flag.Swallow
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

namespace Launch
variable (u : Launch e q)

theorem field_member (g : u.crew i c (e.uid a₀) v) (b : i < e.len q) : u.Y a₀ = v := by
  rcases (e.env.attends u.ready (actual b) g).1 with b|⟨j,_,l,_,rfl⟩
  · exact (u.ready.clean.apart _ _ _ b a₀ rfl).elim
  obtain rfl := e.keys.key_inj l
  rfl

theorem touch (g : u.crew i c j v) (b : i < e.len q) :
    u.Q c j v ∨ ∃ a ∈ Ridge.region e.p q e.pick (i+1) \ Ridge.region e.p q e.pick i,
      e.uid a = j ∧ Beam.want e.s c a ∧ u.Y a = v := by
  obtain ⟨Y,h⟩ := (e.env.rota u.ready).admissible i b
  rcases h _ _ _ g with ⟨a,m,rfl,w,_⟩|d
  · exact .inr ⟨a,m,rfl,w,u.field_member g b⟩
  exact .inl d
end Launch

namespace Receipt
variable (a : Receipt e q)

def display := Beam.fill (Station.Stroke.start ∘ a.D) (a.T (e.len q)).chart (e.len q)
def reg := registry e.s e.uid (e.len q) a.T a.D
theorem region_at (h : 0 < i) (b : i ≤ e.len q) :
    (a.T i).chart.dom = ↑(Ridge.region e.p q e.pick i) := by
  cases i with
  | zero => omega
  | succ i =>
    obtain ⟨r,d,g⟩ := exists_beat (show i < Ridge.finish e.p q from b)
    obtain ⟨_,_,_,w,_⟩ := a.done.log.saved i b _ _ g
    obtain ⟨_,c⟩ := w.result
    rw [a.done.past _ b,g.finalArea (e.env.rota a.u.ready).linked]
    exact c.toRim.area (E:=e.E)

theorem on_axis (h : t ≤ e.len q) (b : a₀ ∈ (a.T t).chart.dom) :
    (a.display t).atRow a₀ = rowsAt a.T t a₀ :=
  (((a.done.course.stored (e.nonempty q)).sequence.physical.destination h).2 a₀ b).2.symm

theorem full_area : (a.T (e.len q)).chart.dom = ↑(Body e.p q) := terminal_area a.done

theorem dormant (h : t ≤ e.len q) (b : a₀ ∈ Body e.p q) (u : a₀ ∉ (a.T t).chart.dom) :
    (a.display t).atRow a₀ = a.u.Y a₀ := by
  have y := (a.done.course.stored (e.nonempty q)).sequence
  obtain ⟨i,l,v,d,f⟩ := Moor.admitted y h (show a₀ ∈ (a.T (e.len q)).chart.dom by
    rw [a.full_area];exact b) u
  have z := a.done.course.arrivals i v false (e.uid a₀) ((a.D i).start.atRow a₀)
    ⟨i,le_rfl,Nat.lt_succ_self _,.inr ⟨_,d,f,rfl,.inl rfl,rfl⟩⟩
  exact (y.physical.dormant l v f d).trans (a.u.field_member z v).symm

theorem seed (b : a₀ ∈ (a.T 0).chart.dom) : rowsAt a.T 0 a₀ = a.u.Y a₀ := by
  rw [rowsAt,a.done.past 0 (Nat.zero_le _),a.done.seed]
  rw [a.done.past 0 (Nat.zero_le _),a.done.seed] at b
  exact physical_row a.u.skiff b

theorem present (g : k ≤ pos e.p q+1) (h : t = time e.p q k) (b : a₀ ∈ Body e.p q) :
    (a.display t).atRow a₀ =
      if a₀ ∈ Flock.footprint e.p q k then rowsAt a.T t a₀ else a.u.Y a₀ := by
  have m : t ≤ e.len q := h.trans_le ((regular _ _).mono g le_rfl)
  by_cases z : k = 0
  · have i : t = 0 := by subst k;simpa [time] using h
    rw [z,i,Flock.vacant,ite_eq_right (notMem_empty _)]
    by_cases y : a₀ ∈ (a.T 0).chart.dom
    · exact (a.on_axis (Nat.zero_le _) y).trans (a.seed y)
    exact a.dormant (Nat.zero_le _) b y
  have u : 0 < t := by rw [h];cases k;omega;rw [time_next,Ridge.width];split <;> omega
  have y : (a.T t).chart.dom = ↑(Flock.footprint e.p q k) := by
    rw [a.region_at u m,Flock.foot (e.env.rota a.u.ready).linked g (Nat.pos_of_ne_zero z),h]
  split
  next t => exact a.on_axis m (by rw [y];exact t)
  next t => exact a.dormant m b (by rw [y];exact t)

theorem registry_at (h : t ≤ e.len q) :
    a.reg t = Flock.slice e.p q e.s e.ξ (a.display t).atRow (cabinet a.T t) := by
  have e₀ : (a.display t).dom = ↑(Body e.p q) :=
    ((a.done.course.stored (e.nonempty q)).sequence.physical.final_size h).trans a.full_area
  change (fun c j v => (∃ i ∈ (a.display t).dom, e.uid i = j ∧ Beam.want e.s c i ∧
    (a.display t).atRow i = v) ∨ cabinet a.T t c j v) = _
  rw [e₀]
  rfl

theorem final : a.reg (e.len q) = Flock.slice e.p q e.s e.ξ a.Y a.arms := by
  rw [a.registry_at le_rfl]
  exact Flock.slice_congr (fun i h => a.on_axis le_rfl (by rw [a.full_area];exact h)) rfl
end Receipt
end NR15.Flag.Aux.Vessel.Win
