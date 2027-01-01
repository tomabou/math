import FastLDMI.Wave.Model

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Wave
open Arms Dag TJ TJ.Cull
noncomputable section

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {A L J U R Z : Finset I} {φ ψ ξ : I → I} {C : Board I K}
    {ρ η τ : I → K} {i j k p : I}
    {P Q : Script I K} {S : List (Script I K)} {T : List (I × I)}
    {o : Order I} {n : ℕ}

variable {b : Bool} {x : Column I K} {c : K}

variable {s z : State I} {y : Bool} {v : Reply I K}

namespace Turn
variable (e : Turn C A p k s x b y J ψ P v)
include e


theorem zero : Paint (view (symbols (put C k x)) 0) (step k A b)
    (insert k s.left) (plug k s.rep) ∧
    Fade (view (symbols (put C k x)) 0) univ (insert k s.left) := by
  have h := inflate e.dock e.new e.start.zero 0
  rwa [next_zero] at h

theorem keep (m : On C A k ρ s.left s.rep) (o : P.Silent (next k ρ c)) :
    On C A k ρ (J.erase k) ψ := by
  obtain ⟨g,f⟩ := inflate e.dock e.new m c
  obtain ⟨d,t,_⟩ := (e.probe.report g f).fail o
  exact deflate e.dock m.zero t (f.trans d)

theorem end_eq : live (step k A b) J ψ = cells A (result k J ψ v) := by
  obtain ⟨g,f⟩ := e.zero
  exact after e.dock g ((e.probe.report g f).fail P.silent_zero).2.1 e.probe

theorem start_eq :
    live (step k A b) (insert k s.left) (plug k s.rep) = insert k (cells A s) :=
  before e.start.zero b

theorem valid : Valid C A k (result k J ψ v) := by
  refine ⟨e.keep (c := 0) e.start.zero (by rw [next_zero];exact P.silent_zero),?_⟩
  rw [←e.end_eq];exact e.cull.mask

theorem subset : cells A (result k J ψ v) ⊆ cells A s := by
  have r := e.cull.state.lives
  rw [e.start_eq,e.end_eq] at r
  exact fun i m => (mem_insert.mp (r m)).resolve_left (fun a => e.valid.gap (a ▸ m))

theorem charge :
    P.count + (cells A (result k J ψ v)).card ≤ (cells A s).card + 1 ∧
    P.size + 16*(cells A (result k J ψ v)).card ≤ 16*(cells A s).card + 28 := by
  obtain ⟨g,f⟩ := e.zero
  have h := e.probe.cost g (fun _ => rfl)
  have d := ((e.probe.report g f).fail P.silent_zero).2.1
  rw [← live_card g.sub,← live_card d.sub,e.start_eq,e.end_eq,
    card_insert_of_notMem e.start.gap] at h
  omega

theorem rep (n : i ∈ A) : ψ (s.rep i) = ψ i := by
  have h := e.cull.state.follow i (sub_step n)
  rwa [plug_eq (e.dock.ne n)] at h


end Turn
end
end FastLDMI.Wave
