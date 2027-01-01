import FastLDMI.Global.Travel
import FastLDMI.Distance.Light
import FastLDMI.Pulse.Sum

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Numeric Distance
noncomputable section
namespace Stations
open MM (Result)
open Arms.Dag (steps)
variable {T I V W K : Type} [Fintype V] [DecidableEq V]
    [Fintype T] [DecidableEq T] [Fintype I] [DecidableEq I] [DecidableEq W]
    {B : Numeric.Tree T W} {D : MatrixD V W} {u : Axis T} {v : Axis V} {w : Axis W}
    {P Q : Finset W} {l : Finset T} {i j : V} {a e : W}
    {N n d M b h κ : ℕ} {q r : W → ℕ} {f : W → Option ℕ}

def limits (B : Numeric.Tree T W) (a : W) : List W → Result (Option ℕ)
  | [] => ⟨none,steps [.read,.jump,.read,.write]⟩
  | e::es =>
    let z := limits B a es
    let p := if e ∈ B.edges ∧ (B.src e = a ∨ B.dst e = a) then
      Numeric.Tree.pushBound (B.len e) z.value else z.value
    ⟨p,z.cost+steps [
      .read,.jump,.read,.read,.read,.read,.read,.read,.jump,.read,
      .read,.read,.jump,.read,.read,.read,.jump,.read,.read,.read,
      .read,.read,.read,.read,.jump,.read,.read,.jump,.read,.write]⟩

theorem limits_ok (B : Numeric.Tree T W) (a : W) (r : List W) :
    (limits B a r).value = B.limit none r a ∧ (limits B a r).cost ≤ 4+30*r.length := by
  induction r with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons e r ih =>
    rw [limits,List.length_cons]
    refine ⟨?_,?_⟩
    · simp only [ih.1,Numeric.Tree.limit,List.foldr_cons,Numeric.Tree.mem_incident]
    have := ih.2
    dsimp only [steps,List.length_nil,List.length_cons]
    omega

theorem near_iff (w : Axis W) :
    Near B q a ↔ ∀ r, B.limit none w.indices a = some r → q a < r+r := by
  constructor
  · intro y r k
    rcases (B.least_limit _ _ _).hit r k with h|⟨e,_,j,s⟩
    · cases h
    have z := y e j
    omega
  intro y e h
  obtain ⟨r,k,p⟩ := (B.least_limit none w.indices a).bound _
    (.inr ⟨_,w.contains e,h,rfl⟩)
  have := y r k
  omega

end Stations

end
end FastLDMI.Gliding
