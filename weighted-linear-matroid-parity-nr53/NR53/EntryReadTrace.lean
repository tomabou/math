import NR53.EntryReadBill
import NR53.UncutPosted

/-! A clock script occupying exactly its allotted length has no gaps. At every actual pulse the reported grid is the physical rectangle. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Uncut.Timeline.Track
open Finset Front Alarm Held.Online
namespace Contacts
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {a : Track F}
variable {p : Alarm.Relay.Scan F} {c j : ℕ} {S : I → Track F} {k : I → ℕ}
open Front.Pulse.Journal

section
variable {z : Cabinet F} {D : Alarm.Plan} {A : Relay.Cache} {op : Mem Relay.Order}
  {ref : Mem (Front.Drive F)} {raws : Mem (Grid F)} {i N m : ℕ}

theorem duration (g : Relay.Script D op ref raws z A i N m) :
    i + Relay.period D * m ≤ N := by
  induction g with
  | done h _ => simpa using h
  | more _ a _ _ _ _ _ ih => rw [Nat.mul_succ];omega

theorem exact_grid (g : Relay.Script D op ref raws z A i N m)
    (e : i + Relay.period D * m = N) (l : j < m) :
    Between (armed (hopBack^[j] z)) (raws (i+Relay.period D*j+(rows D+Alarm.cols D))) := by
  induction g generalizing j with
  | done => omega
  | @more y K i₀ i₁ N m _ a _ _ _ v r ih =>
    rw [Nat.mul_succ] at e
    have t := duration r
    have q : i₀ = i₁ := by omega
    subst i₁
    cases j with
    | zero => simpa using v
    | succ j =>
      rw [Function.iterate_succ_apply,Nat.mul_succ,
        show i₀+(Relay.period D*j+Relay.period D) = i₀+Relay.period D+Relay.period D*j by omega]
      exact ih (by omega) (by omega)

theorem material (v : a.Sound) (l : j < a.stops) :
    Held.Stored (a.during j) a.capacity ∧
    Between (stageAt a.start j) (Held.view (a.during j)) := by
  obtain ⟨s,b⟩ := v.inside (pulse_lt l)
  rw [pulse_view] at s b
  have q := exact_grid v.script (zero_add _) l
  rw [zero_add] at q
  refine ⟨s,Stream.from_frame q ?_ ?_ b⟩
  · have d : (a.during j).1.1 = a.high := congrArg Prod.fst live_dim
    rw [d,dims]
    exact (by have := v.fit.rows;change a.top < a.high;omega)
  have d : (a.during j).1.2 = a.cols := congrArg Prod.snd live_dim
  rw [d,dims,v.axes]
  exact v.fit.cols

end

end Contacts

end NR53.Phys.Uncut.Timeline.Track
