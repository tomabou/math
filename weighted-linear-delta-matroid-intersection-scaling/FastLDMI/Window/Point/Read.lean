import FastLDMI.Window.Point.End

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

instance dueDec (m : V → V) (q : V → ℤ) (a : V → Star.Kind) (i : V) :
    Decidable (due m q a i) := by unfold due;infer_instance

/-- One triangular equation at the unique equality of this coordinate.
The last arithmetic scalar covers the field division. -/
def obtainRow (π : Plate V K) (z₁ : Trace (H V)) (ρ : V → V → Result K)
    (f : V → K) (i : V) :=
  let k := anchor z₁ i
  let p := ρ k i
  let q₀ := ρ (π.m k) i
  let r := ρ k (π.m i)
  let y := (p.value - charged π.m π.q f i k * q₀.value) / r.value
  (⟨y,p.cost+q₀.cost+r.cost+
    steps [
      .read,.read,.read,.read,.read,.read,.read,.read,.jump,.jump,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.add,.add,.read,.jump,.jump,
      .read,.read,.read,.read,.read,.mul,.add,.mul,.write,.write]⟩ : Result K)

def append (π : Plate V K) (a : V → Star.Kind) (z₁ : Trace (H V))
    (ρ : V → V → Result K) (f : V → K) (i : V) :=
  let w := if due π.m π.q a i then obtainRow π z₁ ρ f i else ⟨0,steps [.read]⟩
  (⟨Function.update f i w.value,w.cost+
    steps [
      .read,.read,.read,.read,.read,.read,.read,.read,.jump,.jump,
      .read,.read,.read,.read,.read,.read,.read,.read,.jump,.jump,
      .read,.read,.read,.read,.read,.read,.read,.write,.write,.write]⟩ : Result (V → K))

theorem append_ok (p : Motor.Probes ρ x.B κ) (a : V → Star.Kind)
    (z₁ : Trace (H V)) (f : V → K) (i : V) :
    let y := append (plate x) a z₁ ρ f i
    y.value = Function.update f i
      (if due x.m x.q a i then repair x f i (anchor z₁ i) else 0) ∧
      y.cost ≤ 100 + 3*κ := by
  have v₀ := p (anchor z₁ i) i
  have v₁ := p (x.m (anchor z₁ i)) i
  have v₂ := p (anchor z₁ i) (x.m i)
  by_cases h : due x.m x.q a i
  · simp only [append,obtainRow,plate,h,if_true,v₀.1,v₁.1,v₂.1,steps,List.length_cons,
      List.length_nil]
    exact ⟨rfl,by omega⟩
  simp only [append,plate,if_neg h,steps,List.length_cons,List.length_nil]
  exact ⟨trivial,by omega⟩

end Point

end
end FastLDMI.Gliding
