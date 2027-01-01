import FastLDMI.Window.Alarm.Reach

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

def Probe (m : V → V) (q : V → ℤ) (f : V → K) (l : ℤ)
    (ρ : V → V → Result K) (i j : V) :=
  let w := Cruise.through m q f (l+1)
  let p := ρ j i
  let r := ρ j (m i)
  let s := ρ (m j) i
  let t := ρ (m j) (m i)
  let y := p.value - w i * r.value - w j * (s.value - w i * t.value)
  (⟨y,p.cost+r.cost+s.cost+t.cost+
    steps [
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.add,.add,.mul,.jump,
      .read,.read,.read,.read,.read,.read,.add,.add,.mul,.jump,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.mul,.add,.mul,.add,.mul,.add,.write]⟩ : Result K)

theorem probe_ok (σ : Schedule x.m a x.q f) (e : Motor.Probes ρ x.B κ)
    (i j : V) (l : ℤ) :
    let y := Probe x.m x.q f l ρ i j
    y.value = contact x f (l+1) j i ∧ y.cost ≤ 100+4*κ := by
  obtain ⟨p,u₀⟩ := e j i
  obtain ⟨r,u₁⟩ := e j (x.m i)
  obtain ⟨s,u₂⟩ := e (x.m j) i
  obtain ⟨t,u₃⟩ := e (x.m j) (x.m i)
  simp only [Probe,contact,Motion.Code.sparse,(σ.saved _).same_rate,
    p,r,s,t,steps,List.length_cons,List.length_nil]
  exact ⟨rfl,by omega⟩

variable [DecidableEq K]

def test (m : V → V) (q : V → ℤ) (a : V → Star.Kind) (f : V → K)
    (ρ : V → V → Result K) (r : V × V) :=
  let k := weigh m a q r.1 r.2
  let w := Probe m q f k.value ρ r.1 r.2
  (⟨decide (m r.2 ≠ m r.1 ∧ w.value ≠ 0),k.cost+w.cost+
    steps [
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.jump,.jump,.read,.read,.write,.write]⟩ : Result Bool)

theorem test_ok (σ : Schedule x.m a x.q f) (e : Motor.Probes ρ x.B κ)
    (i j : V) :
    let y := test x.m x.q a f ρ (i,j)
    (y.value ↔ x.m j ≠ x.m i ∧ contact x f (time x.m a x.q i j+1) j i ≠ 0) ∧
    y.cost ≤ 180+4*κ := by
  obtain ⟨h,v₀⟩ := probe_ok σ e i j (time x.m a x.q i j)
  simp only [test,weigh,h,decide_eq_true_eq,steps,List.length_cons,List.length_nil]
  exact ⟨trivial,by omega⟩

end Alarm

end
end FastLDMI.Gliding
