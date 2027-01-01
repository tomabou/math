import FastLDMI.Window.Weak.Mask

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Motion Tier
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {n m b κ : ℕ} {θ c : ℤ} {x y : Store V K} {P : Book V K} {Y : Bin V K}
  {L M : Polar.Change V K} {t : Finset V} {g : V → V} {A : Matrix V V K}

namespace Weak
open Patch Conform Tier.Sectional Total
variable {z : Store V K} {i j h : V} {W : Polar.Change V K}
  {B X : Matrix V V K} {R : V → Prop} {D : Decision V K}
  {u : ℤ} {s : Scan.State (Polar.H V) K} {a d N : ℕ} {F : Finset V}
  {v : Axis V} {β : MM.Bank} {ε γ : ℝ}

open MM (Result)
open Arms.Dag (steps)

def phase (q : V → ℤ) (t : Finset V) : List V → Result ℤ
  | [] => ⟨0,steps [.read,.jump,.read,.write]⟩
  | i::l =>
    if i ∈ t then
      ⟨q i,steps [.read,.jump,.read,.read,.read,.read,.jump,.read,.read,.read,.write,.write]⟩
    else
      let y := phase q t l
      ⟨y.value,y.cost+steps [.read,.jump,.read,.read,.read,.read,.jump,.read,.read,.read,.write,.write]⟩

theorem phase_cost (q : V → ℤ) (t : Finset V) (l : List V) :
    (phase q t l).cost ≤ 4+12*l.length := by
  induction l with
  | nil => exact le_rfl
  | cons i l ih =>
    rw [phase,List.length_cons]
    split <;> simp only [steps,List.length_nil,List.length_cons] <;> omega

theorem phase_mem (q : V → ℤ) {l : List V} (h : i ∈ t) (p : i ∈ l) :
    ∃ j ∈ t, (phase q t l).value = q j := by
  induction l with
  | nil => simp at p
  | cons j l ih =>
    rw [phase]
    split
    · exact ⟨j,by assumption,rfl⟩
    exact ih ((List.mem_cons.mp p).resolve_left (fun e => by subst j;contradiction))

theorem phase_ok (v : Axis V) (e : Active P.toInput x t c) :
    Active P.toInput x t (phase x.q t v.indices).value := by
  refine ⟨e.single,?_⟩
  intro i h
  obtain ⟨j,r,u⟩ := phase_mem x.q h (complete v i)
  rw [u,e.parity i h,e.parity j r]

variable [DecidableEq K]

def program (β : MM.Bank) : Algorithm V K := fun v x mate owner g t b => do
  let q ← Pulse.ref x.q
  let c ← Pulse.invoke (phase q t v.indices)
  let F ← rows v g t
  let y ← Pulse.invoke (Flight.travel v β mate owner F t c b x)
  Pulse.snd y

def fare (γ ε : ℝ) (N : ℕ) := Flight.rate γ ε N + 110

end Weak

end
end FastLDMI.Gliding
