import Rank2.Device.Interface
import Rank2.Device.Assets.Inner
import Rank2.OnlineDelay.Ready
import Rank2.OnlineMerge.Pair

/-! The lower-level compiler takes only matrix schemes, integer
parameters and a catalogue. All correctness witnesses are guarded.
In particular the service for the delayed matrix is assembled here
from its three matrix schemes. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
namespace Rank2.Device.Assets
open Online UniformMM

structure Params where
  inner : Inner
  merge : Config
  radix : ℕ
  activation : ℕ
  linear : Config
  feed : Config
  panels : Config
  part : Config
  moves : OnlineDelay.Schemes
  grid : ℕ
  width : ℕ
  merge_ok : 2 ≤ radix
  active_ok : 2 ≤ activation

/-- Specifications and their proofs. They carry no executable
implementation of a variable-size query. -/
structure Correct (x : Params) where
  family : OnlineAssets.Family x.grid
  driver : OnlineDelay.Driver family.rates.η family.rates.c family.rates.slow family.rates.accessP
  ready : OnlineAssets.Prepared family x.linear x.activation x.width
  inside : family.inner = x.inner.plan
  pairs : family.fuse = OnlineMerge.fuse x.merge x.radix
  feed : x.feed = family.rates.feedKit
  panels : x.panels = family.rates.panelKit
  uses : family.rates.driver = some driver
  delays : driver.service = OnlineDelay.build x.part x.moves

structure Input where
  params : Params
  η : Guard ℝ
  proof : ∃ c : Correct params, c.family.rates.η = η.spec

noncomputable def Input.logical (u : Input) : Correct u.params := Classical.choose u.proof

variable (x : Params) (h : Guard (Correct x))

def stock (g : Guard (OnlineAssets.Family x.grid)) (he : g.spec = h.spec.family) :
    OnlineAssets.Stock g.spec.rates x.grid 65537 22529 (Inner.budget+8192) 352 := by
  refine OnlineAssets.stock g x.linear x.activation x.width x.active_ok ?_ ?_ ?_ ?_
  · rw [he]
    refine ⟨x.feed,h.spec.feed,x.panels,h.spec.panels,Guard.wrap h.spec.driver,?_,?_⟩
    · rw [Guard.spec_wrap]
      exact h.spec.uses
    · rw [Guard.spec_wrap,h.spec.delays]
      exact OnlineDelay.runs x.part x.moves
  · rw [he]
    exact h.spec.ready
  · rw [he,h.spec.inside]
    exact x.inner.execute
  · rw [he,h.spec.pairs]
    exact OnlineMerge.fuseEC x.merge x.merge_ok

def compile (u : Input) : Resources := by
  let h := Guard.wrap u.logical
  let s := stock u.params h (Guard.wrap h.spec.family) (Guard.spec_wrap _)
  refine ⟨Guard.wrap h.spec.family.rates,u.params.grid,
    65537,22529,Inner.budget+8192,352,?_⟩
  rw [Guard.spec_wrap]
  rw [Guard.spec_wrap] at s
  exact s

theorem parameter (u : Input) : (compile u).f.spec.η = u.η.spec := by
  change (Guard.wrap (Guard.wrap u.logical).spec.family.rates).spec.η = _
  rw [Guard.spec_wrap,Guard.spec_wrap]
  exact Classical.choose_spec u.proof

end Rank2.Device.Assets
