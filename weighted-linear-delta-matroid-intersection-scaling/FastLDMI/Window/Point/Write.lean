import FastLDMI.Window.Point.Correct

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

def triangular (π : Plate V K) (a : V → Star.Kind) (z₁ : Trace (H V))
    (ρ : V → V → Result K) : List V → (V → K) → Result (V → K)
  | [],f => ⟨f,steps [.read,.jump,.read,.write]⟩
  | i::l,f =>
    let y := append π a z₁ ρ f i
    let r := triangular π a z₁ ρ l y.value
    ⟨r.value,y.cost+r.cost+steps [
      .read,.jump,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.write]⟩

theorem triangular_ok {l₀ : List V} (h : InForce x a t c z₁)
    (e : Motor.Probes ρ x.B κ)
    (k₀ : l₀.Pairwise (fun i j => rank z₁ i ≤ rank z₁ j))
    (k₁ : Correct x z₁ a f l₀) :
    let j := triangular (plate x) a z₁ ρ l₀ f
    Designed x z₁ a j.value ∧ j.cost ≤ 4+(120+3*κ)*l₀.length := by
  induction l₀ generalizing f with
  | nil =>
    rw [triangular]
    exact ⟨k₁.finish,by simp [steps]⟩
  | cons i l ih =>
    obtain ⟨s₀,s₁⟩ := List.pairwise_cons.mp k₀
    obtain ⟨e₀,e₁⟩ := append_ok e a z₁ f i
    obtain ⟨u₀,u₁⟩ := ih s₁ (k₁.put h s₀)
    simp only [triangular,e₀,steps,List.length_cons,List.length_nil,mul_add,mul_one]
    exact ⟨u₀,by omega⟩

def write (v : Axis V) (π : Plate V K) (a : V → Star.Kind) (z₁ : Trace (H V))
    (ρ : V → V → Result K) :=
  let r := Spool.fill v fun i => ⟨rank z₁ i,steps [
      .read,.read,.read,.read,.read,.read,.read,.read,.write,.write]⟩
  let y := Gliding.sort r.value v.indices
  let g := Spool.fill v fun _ => ⟨(0:K),steps [.read,.write]⟩
  let p := triangular π a z₁ ρ y.value g.value
  (⟨p.value,r.cost+y.cost+g.cost+p.cost+steps [
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.write]⟩ : Result (V → K))

end Point

end
end FastLDMI.Gliding
