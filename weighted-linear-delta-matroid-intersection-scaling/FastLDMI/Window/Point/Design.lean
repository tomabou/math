import FastLDMI.Window.Point.Write

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Motion Star Scan
noncomputable section
namespace Point
open Cruise SpanRun Transit
open Tier.Sectional (remainder remainder_between)
open Canopy (cut Deep mem_cut)
open DTree (Index)
open Patch Foil Total Watch
open MM (Result)
open Polar.Port
open Arms.Dag (steps)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j k : V} {F J t : Finset V} {m : V → V} {q : V → ℤ}
  {u θ c : ℤ} {P : Tier.Book V K} {Y : Tier.Bin V K}
  {A B X : Matrix V V K} {M L : Polar.Change V K}
  {x y z : Store V K} {v : Axis V} {u₀ : Axis (H V)} {n b d : ℕ}
  {R T : V → Prop} {D δ : Decision V K} {order : List V} {κ : ℕ}
  {f g : V → K} {z₁ : Trace (H V)} {r : H V → ℕ} {s : State (H V) K}

variable {a : V → Star.Kind} {l : ℤ} {f₀ g₀ k₀ : V → K}
  {ρ : V → V → Result K} {π : Plate V K}

theorem write_ok (v : Axis V) (h : InForce x a t c z₁) (e : Motor.Probes ρ x.B κ) :
    let q := write v (plate x) a z₁ ρ
    Designed x z₁ a q.value ∧ q.cost ≤ 300*(κ+v.len.log2+1)*(v.len+1) := by
  obtain ⟨⟨s₀,s₁⟩,s₂⟩ := Gliding.sort_ok (rank z₁) v.indices
  let l₀ := (Gliding.sort (rank z₁) v.indices).value
  have k : Correct x z₁ a 0 l₀ := by
    have u : ∀ i, i ∈ l₀ := fun i => s₀.mem_iff.mpr (v.contains i)
    exact ⟨fun i n => (n (u i)).elim,fun i n => (n (u i)).elim⟩
  obtain ⟨t₀,t₁⟩ := triangular_ok h e s₁ k
  have d : l₀.length = v.len := s₀.length_eq
  change _ ≤ 4 + _ * l₀.length at t₁
  rw [d] at t₁
  change _ ≤ 19 + 110*(v.len.log2+1)*v.len at s₂
  refine ⟨t₀,?_⟩
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Spool.array v (rank z₁) 10) s₂)
      (Spool.array v (0:V → K) 2)) t₁) 40)
  ring_nf
  omega

end Point

end
end FastLDMI.Gliding
