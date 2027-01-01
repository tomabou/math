import FastLDMI.Window.Alarm.Cap

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Motion Star Scan
noncomputable section
namespace Alarm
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

variable {d₀ : V → ℤ} {e₀ : V × V}

structure Stop (x : Store V K) (a : V → Star.Kind) (z₁ : Trace (H V))
    (f : V → K) (u l : ℤ) : Prop where
  planned : Point.Designed x z₁ a f
  pass : Transit.Interval x a f l
  bound : l ≤ u
  halt : Cruise.event x a f l → Pins x a (l+1) → l = u

theorem picked (v : Axis V) (σ : Point.Designed x z₁ a f)
    (h : Nearest x a f (cap (plate x) a u v.indices).value l) :
    Stop x a z₁ f u l := by
  obtain ⟨p,e⟩ := (cap_spec v x a u l).mp h.bound
  refine ⟨σ,⟨σ.scheduled,e,h.nonnegative,h.inside⟩,p,?_⟩
  intro q g
  by_contra k
  have r := (cap_spec v x a u (l+1)).mpr ⟨by omega,g⟩
  have s₀ := h.barrier.resolve_right (not_not.mpr q)
  omega

variable [DecidableEq K]

def schedule (v : Axis V) (π : Plate V K) (a : V → Star.Kind) (z₁ : Trace (H V))
    (ρ : V → V → Result K) (u : ℤ) :=
  let f := Point.write v π a z₁ ρ
  let h := cap π a u v.indices
  let y := find v π a f.value ρ h.value
  (⟨(f.value,y.value),f.cost+h.cost+y.cost+
    steps [
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.write,.write]⟩ : Result ((V → K) × ℤ))

theorem estimate (n b k : ℕ) :
    300*(b+n.log2+1)*(n+1)+(4+30*n)+
    1300*(180+4*b+n.log2+1)*(n+1+k)+40 ≤
    240000*(b+n.log2+1)*(n+1+k) := by
  ring_nf
  omega

theorem schedule_ok (v : Axis V) (h : Open P Y R t c θ x L a z₁)
    (e : Motor.Probes ρ x.B κ) (v₀ : 0 ≤ u) :
    let y := schedule v (plate x) a z₁ ρ u
    Stop x a z₁ y.value.1 u y.value.2 ∧
      y.cost ≤ 240000*(κ+v.len.log2+1)*(v.len+1+(passed x a y.value.2).card) := by
  obtain ⟨σ,r₀⟩ := Point.write_ok v h.force e
  have k := (cap_spec v x a u 0).mpr ⟨v₀,zero h.available.cache a⟩
  have p : (cap (plate x) a u v.indices).cost ≤ 4+30*v.len := (cap_ok x a u _).2
  obtain ⟨w,z⟩ := find_ok h.force.flow σ.scheduled e v k
  exact ⟨picked v σ w,(Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add r₀ p) z) 40).trans
    (estimate _ _ _)⟩

end Alarm

end
end FastLDMI.Gliding
