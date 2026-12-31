import Rank2.Device.Assets.Exposure
import Rank2.OnlineInner.Ready

/-! Numerical seeds for the internal tell/show pair. The two searches
may have distinct matrix configurations, but receive no callbacks. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
namespace Rank2.Device.Assets
open Online Internal Internal.Cut Internal.Cut.Docket OnlineInner
variable {a c : ℕ} {ε : ℝ} {need : Bool}

structure AtomSeed where
  prime : OnlineWeight.Scheme
  center : OnlineInner.Supply

namespace AtomSeed
variable (s : AtomSeed)
noncomputable def spec (need : Bool) (f : Secondary) :=
  built s.center need (direct s.prime need f)

abbrev cost (c a : ℕ) := c+a+2097152+80+2097152+1

def run (need : Bool) (f : Guard Secondary) (e : SecondaryRun f.spec c a) :
    Runs (s.spec need f.spec) (cost c a) 104 := by
  let q := directRun s.prime need f e
  let j := builtEC s.center need (Guard.wrap (direct s.prime need f.spec))
    (c:=c+a+2097152) (a:=80) (by rw [Guard.spec_wrap];exact q)
  rw [Guard.spec_wrap] at j
  exact j

theorem exists_spec (ht : Theory) (hε : 0 < ε) {f : Secondary}
    (h : Irregular f need (Star.exponent need ε)) :
    ∃ x : AtomSeed, OnlineInner.Rates (x.spec need f) need (Star.exponent need ε) := by
  obtain ⟨S,hs⟩ := residual ht hε h
  obtain ⟨T,hr⟩ := built_rate hε hs
  exact ⟨⟨S,T⟩,hr⟩

end AtomSeed

structure Inner where
  first : AtomSeed
  second : AtomSeed
  focus : Packets.Cluster
  finish : OnlineInner.Supply
  expose : OnlineExposure.Program.Engine
  align : Align

namespace Inner
variable (s : Inner)
noncomputable def residualPlan := Packets.solve s.focus s.finish s.expose.plan
noncomputable def tell := s.first.spec false skip
noncomputable def showAt := s.second.spec true s.residualPlan
noncomputable def plan := pair s.align s.tell s.showAt

abbrev C := OnlineExposure.speed+1+Packets.tariff
abbrev A := 512+65536+1+1+1+1024
abbrev firstCost := AtomSeed.cost permit 4
abbrev secondCost := AtomSeed.cost C A
abbrev budget := permit+1+(firstCost+104+secondCost+104+2097152)

def secondary : SecondaryRun s.residualPlan C A := by
  let e := Packets.solveRun s.focus s.finish (Guard.wrap s.expose.plan)
    (c:=OnlineExposure.speed+1) (a:=512+65536+1+1+1)
    (by rw [Guard.spec_wrap]; exact s.expose.execute)
  rw [Guard.spec_wrap] at e
  exact e

def decideRun : Runs s.tell firstCost 104 := by
  let e := s.first.run false (Guard.wrap skip) (c:=permit) (a:=4)
    (by rw [Guard.spec_wrap]; exact skipEC)
  rw [Guard.spec_wrap] at e
  exact e

def witnessRun : Runs s.showAt secondCost 104 := by
  let e := s.second.run true (Guard.wrap s.residualPlan) (c:=C) (a:=A)
    (by rw [Guard.spec_wrap]; exact s.secondary)
  rw [Guard.spec_wrap] at e
  exact e

def execute : OnlineInner.Executes s.plan budget 352 := by
  have p := programs (c:=firstCost) (a:=104) (u:=secondCost) (v:=104)
    s.align (Guard.wrap s.tell) (Guard.wrap s.showAt)
  rw [Guard.spec_wrap,Guard.spec_wrap] at p
  exact p s.decideRun s.witnessRun

theorem exists_spec (hε : 0 < ε) :
    ∃ s : Inner, Tells s.plan ε ∧ Shows s.plan ε := by
  have ht : Theory := ⟨Expose.reveal,Expose.preserve,Expose.generic⟩
  obtain ⟨y,hy⟩ := AtomSeed.exists_spec (need:=false) ht hε
    (skip_rate (s:=9/4+ε) (by linarith))
  obtain ⟨E,he⟩ := OnlineExposure.engine_exists hε
  obtain ⟨S,hp,hf⟩ := Rotation.focused hε
  obtain ⟨T,hT⟩ := Packets.irregular ht.reveal hε hp hf he
  obtain ⟨z,hz⟩ := AtomSeed.exists_spec (need:=true) ht hε hT
  have hj := joined (need:=false) (s:=9/4+ε) hy (by linarith)
  obtain ⟨U,hs⟩ := final_rate hε (gives hε hz)
  refine ⟨⟨y,z,S,T,E,U⟩,?_,hs⟩
  obtain ⟨l,D,P,hD,h⟩ := hj
  refine ⟨l,D,P,hD,?_⟩
  intro d m hd
  obtain ⟨w,hw,hb⟩ := h d m hd
  exact ⟨w,hw.decision,hb⟩

end Inner

end Rank2.Device.Assets
