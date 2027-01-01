import FastLDMI.Blocking.Pipe.Tier.LitePhysicalPath

/-! The reported clock is the CPU charge, including the zero-filled installer and the actual trial and replay path. The simultaneous numeric rounds are billed by the enclosing service. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag
open MM (Result Bound tabulate)
open Control Numeric Numeric.Power
noncomputable section

namespace BandInput.Swift

variable {V W D K : Type} [Field K] [DecidableEq K] {d : Curve.Sizes}
    {z : BandInput d V W D K} {y : Prepared d D K}

variable {u v : Answer d D K}
open Lite.Hardware

def cpuTime (z : BandInput d V W D K) (y : Prepared d D K) (u : Answer d D K) :=
  u.cost+(publicSetup z y).cost+60

theorem cpu_bound {r s : ℕ} (h : Curve.Balanced d)
    (p : frontTime z y u ≤ 10^20*searches d.capacity * labor d r s)
    (k : v.cost ≤ 128*u.cost) :
    cpuTime z y v ≤ 10^20*searches d.capacity * labor d r s := by
  have old := orientation (r:=r) (s:=s) (u:=0) h (Nat.zero_le _) (public_cost z y)
  unfold frontTime at p
  unfold cpuTime
  omega

def physicalValue (z : BandInput d V W D K) (y : Prepared d D K) (u : Answer d D K)
    (b : Result (Plot d D K)) (e : Result (Display d D K)) :
    Result (Solution d D K) :=
  ⟨⟨u.value.1,e.value.choice,e.value.color⟩,cpuTime z y u+b.cost+e.cost+200⟩

def Direct (c : Builder) (r : Decoder)
    (z : BandInput d V W D K) (y : Prepared d D K) (p : Result (Solution d D K)) :=
  ∃ u b e, Path z y u ∧ c.run z y u.value.2 b ∧ r.run z y b.value e ∧
    p = physicalValue z y u b e

def directService (c : Builder) (r : Decoder) : Reader where
  run := Direct c r

theorem direct_supply {c : Builder} {r : Decoder} (s : Builds c) (t : Restores r) :
    Available (directService c r) := by
  constructor
  · intro d V W D K _ _ z y u v a f
    obtain ⟨p,b,e,x,j,k,rfl⟩ := a
    obtain ⟨g,m,b',l,w,i,rfl⟩ := f
    cases x.unique l
    cases s.unique j w
    cases t.unique k i
    rfl
  intro d V W D K _ _ z y h short a
  obtain ⟨u,out,f,p⟩ := acquire h short a
  obtain ⟨v,τ,w,clock⟩ := path_ok f
  obtain ⟨b,l,g,m,k⟩ := s.complete h short a p.solved p.strip
  obtain ⟨e,i,q,x,j⟩ := t.complete h short a p.solved g
  have r : c.run z y v.value.2 b := by rw [w];exact l
  refine ⟨_,⟨_,_,_,τ,r,i,rfl⟩,revised z y.live out e.value.color,
    q,p.ordered,x,rfl,?_,?_,?_,?_⟩
  · simp only [physicalValue,w]
    exact p.calls
  · simp only [physicalValue,w]
    exact p.fresh
  · simp only [physicalValue,w]
    exact p.ledger
  exact combined h (cpu_bound h p.time clock) m k j

end BandInput.Swift
end
end FastLDMI.Blocking.Tree

