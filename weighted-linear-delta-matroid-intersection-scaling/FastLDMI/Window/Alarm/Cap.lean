import FastLDMI.Window.Alarm.Nearest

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

def cap (π : Plate V K) (a : V → Star.Kind) (u : ℤ) : List V → Result ℤ
  | [] => ⟨u,steps [.read,.jump,.read,.write]⟩
  | i::s =>
    let y := cap π a u s
    let t := if a i = .pin then
      match π.nodes (π.m i) with
      | .fork l _ _ _ => min (l-1) y.value
      | _ => y.value
    else y.value
    ⟨t,y.cost+steps [
      .read,.jump,.read,.read,.read,.read,.read,.read,.jump,.jump,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.add,.jump,.read,.read,.write]⟩

def lengthAt (x : Store V K) (a : V → Star.Kind) (l : ℤ) (i : V) :=
  a i = .pin → ∀ m g b t, x.nodes (x.m i) = .fork m g b t → l < m

theorem cap_ok (x : Store V K) (a : V → Star.Kind) (u : ℤ) (il : List V) :
    let y := cap (plate x) a u il
    (∀ l : ℤ, l ≤ y.value ↔ l ≤ u ∧ ∀ i ∈ il, lengthAt x a l i) ∧
      y.cost ≤ 4+30*il.length := by
  induction il with
  | nil => simp [cap,steps]
  | cons i s ih =>
    obtain ⟨h,b⟩ := ih
    rw [cap]
    refine ⟨?_,?_⟩
    · intro l
      by_cases n : a i = .pin
      · unfold plate at h
        cases v : x.nodes (x.m i) with
        | fork m g p z =>
          simp only [plate,n,if_true,v,le_min_iff,h,List.forall_mem_cons]
          have q : lengthAt x a l i ↔ l ≤ m-1 := by
            constructor
            · intro w
              have := w n _ _ _ _ v
              omega
            intro w _ l₀ f₀ p₀ z₀ e
            rw [v,Twig.fork.injEq] at e
            omega
          rw [q];tauto
        | _ =>
          simp [plate,n,v,h,List.forall_mem_cons,lengthAt]
      simp [n,h,List.forall_mem_cons,lengthAt]
    dsimp only [steps,List.length_cons,List.length_nil]
    omega

theorem cap_spec (v : Axis V) (x : Store V K) (a : V → Star.Kind) (u l : ℤ) :
    l ≤ (cap (plate x) a u v.indices).value ↔ l ≤ u ∧ Pins x a l := by
  rw [(cap_ok x a u _).1]
  exact and_congr_right' ⟨fun t₀ i => t₀ i (v.contains i),fun t₀ i _ => t₀ i⟩

theorem zero (p : Tier.Cache P Y All x L) (a : V → Star.Kind) : Pins x a 0 := by
  intro i _ m g b t e
  exact (p.stored i trivial).positive e

end Alarm

end
end FastLDMI.Gliding
