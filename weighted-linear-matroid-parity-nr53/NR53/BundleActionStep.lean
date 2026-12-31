import NR53.BundleFrameEnv

/-! Common interface for the two actual programs at a selected rank. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look.ScanEnv
open Finset Reserve Alarm OrderTree Reserve.Splice Reserve.Bundle Reserve.Head
open Skew Skew.Hubs Wedge Skew.Hubs.Delayed Scope
open Stages Phys Phys.Bands Activity Pilot
variable {F X : Type} [Field F] [DecidableEq F] {n : ℕ} {U H : Type} [Fintype U]
  {D : Family F (Fin n) U} {R : Hubs D H} {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
  {w : Look R x P} {c : w.ScanEnv} {u v z : c.Place} {i : Fin n} {K C k t τ b e l j r m : ℕ}

abbrev Act (F : Type) := Code F (Bundle.RankInput F) (Pause F × Head.Pointers)

def Place.input (u : c.Place) (i : Fin n) := c.atRank u.s u.ptr i.val

structure Crossed (u v : c.Place) (t e j m : ℕ) : Prop where
  played : w.Playback c.ρ c.Z c.award c.old c.pins u.u v.u j
  amort : w.Amortized c.β c.ρ u.N u.u u.s v.N v.u v.s t e j
  cursor : v.credit ≤ u.credit + e
  mass : u.fee + m ≤ v.fee
  entries : e ≤ 2*m+7
  advances : ∃ k, Delayed.Chain w.afterHubs (w.eligible c.ρ c.Z v.N) w.fixedOld u.u v.u k
  evolves : Evolves u.s.1.2.1 v.s.1.2.1
  notes : Notes u.s.1.1 v.s.1.1 (t+1)

def Cross (u : c.Place) (i : Fin n) (K : ℕ) (y : (Pause F × Head.Pointers) × ℕ) :=
  ∃ v : c.Place, v.N = c.ρ i+1 ∧ y.1 = (v.s,v.ptr) ∧
  ∃ t e j m, Crossed u v t e j m ∧
    y.2 + K*v.treeCost ≤ K*((t+2+8*(m+1)*(c.β+1))*c.rate + u.treeCost)

theorem Place.at (h : u.N = c.ρ i) :
    w.AtRest c.events c.β c.ρ c.Z (c.ρ i) u.u u.b c.V u.slots u.names c.chart c.J c.tree
      (shown c.directory u.s) :=
  h ▸ u.rest

theorem open_play (a : w.guide.active i) (h : u.N = c.ρ i)
    {d : Delayed.Desk F w.peel.Tops (Fin n)}
    (p : w.Process (w.eligible c.ρ c.Z (c.ρ i+1)) c.award u.u d k j) :
    w.Playback c.ρ c.Z c.award c.old c.pins u.u d j := by
  have y := c.cutoff i a
  exact .visit y.le (Place.at h).stop (by rw [nextSet,ite_eq_left y];exact p)

/-! The skip program moves the physical boundary and recovers a full validated checkpoint and its history. -/
def stride (c : w.ScanEnv) := c.β + access c.height
def Place.selector (u : c.Place) (α : ℕ) :=
  switchInput c.J c.tree u.s.1.2.2 α c.chart c.β u.s.1.1 u.s.2 u.ptr

def Place.borders (u : c.Place) :=
  w.borders (w.eligible c.ρ c.Z u.N) u.u u.s.1.2.1

structure Jumped (u v : c.Place) (α : ℕ) : Prop where
  gate : Log.StopsAt c.J c.tree w.ranksIn u.borders c.ρ u.N n v.N α
  played : w.Playback c.ρ c.Z c.award c.old c.pins u.u v.u 0
  amort : w.Amortized c.β c.ρ u.N u.u u.s v.N v.u v.s 0 0 0
  fee : u.fee ≤ v.fee
  tree : v.treeCost = u.treeCost
  span : w.Passed c.ρ (oldRead u.s.1.1.2.1.1.1) u.s.1.1.2.1.1.2 u.N u.u u.names v.N v.u v.names
  index : v.s.1.2.1 = u.s.1.2.1
  notes : Notes u.s.1.1 v.s.1.1 0

set_option maxHeartbeats 1500000 in
theorem jump_code (F : Type) [Field F] [DecidableEq F] :
    ∃ (p : Code F (Switch F) ((Pointers × ℕ) × Tablet F)) (C : ℕ), 0 < C ∧
    ∀ {n : ℕ} {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
      {x : Cabinet F} {P : H → FamilyOut F (Fin n)} {w : Look R x P}
      {c : w.ScanEnv} (u : c.Place) (α : ℕ),
      Log.Cut c.J c.tree w.ranksIn c.ρ u.N α →
      let y := p.run (u.selector α)
      ∃ v : c.Place, Jumped u v y.1.1.2 ∧ v.ptr = y.1.1.1 ∧
       v.s = ((y.1.2,u.s.1.2),u.s.2) ∧
       y.2 + C*(v.credit*c.stride) ≤ C*((u.credit+2)*c.stride + (c.J+2)) := by
  obtain ⟨p,C,pos,prog⟩ := roster_interval F
  refine ⟨p,C,pos,?_⟩
  intro n U H _ D R x P w c u α h
  have b := prog w (s:=u.s) c.ranked c.schedule c.inj c.notices u.memo (u.peak.indexed w)
    u.le c.cutoff c.file u.rest.marks.2.2 h c.roster u.organized u.indexed u.stamps
    c.valid u.rest u.space
  obtain ⟨time,B,cut,v,nm,k,more,pass,done,space,bill,st,eq⟩ := b
  have clear := w.border_clear cut
  have r := (w.playback_span c.ranked c.schedule c.inj c.notices
    (w.frozen_at u.rest.state.toBuffer) u.rest.stop u.rest.labels c.cutoff pass clear c.award).1
  change w.Playback c.ρ c.Z c.award (oldRead u.s.1.1.2.1.1.1) u.s.1.1.2.1.1.2 u.u v 0 at r
  rw [u.labels] at r
  let y := p.run (u.selector α)
  let z : c.Place := ⟨B,v,k,u.slots,nm,passTo u.s v.next,y.1.1.1,cut.2.1,done,
    u.height,u.labels,space,u.organized,u.indexed,st,
    u.allocated_le.trans (Nat.add_le_add_left more _),u.support⟩
  refine ⟨z,⟨cut,r,bill,?_,rfl,pass,rfl,Notes.step rfl⟩,rfl,?_,?_⟩
  · exact frontFee_mono (.refl _) _ _ _ cut.1
  · exact congrArg (fun a : Tablet F => ((a,u.s.1.2),u.s.2)) eq
  · have l : toll c.β u.s.1.1 = c.stride := congrArg (fun m => c.β + access m) u.height
    rw [l] at time
    exact time

end NR53.Front.Look.ScanEnv
