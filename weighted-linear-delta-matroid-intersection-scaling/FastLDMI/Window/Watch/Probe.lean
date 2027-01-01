import FastLDMI.Window.Reporter.Publish

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Motion Star Scan
noncomputable section
namespace Watch
open Patch Foil DTree Total
open MM (Result)
open Polar.Bundle Polar.Port
open Arms.Dag (steps)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
  {i j h k : V} {F J t : Finset V} {m : V → V} {q : V → ℤ}
  {u θ c : ℤ} {P : Tier.Book V K} {Y : Tier.Bin V K}
  {A B X : Matrix V V K} {M L : Polar.Change V K}
  {x y z : Store V K} {v : Axis V} {u₀ : Axis (H V)} {n b d : ℕ}
  {R T : V → Prop} {D : Decision V K} {order : List V} {κ : ℕ}
  {z₁ : Trace (H V)} {r : H V → ℕ} {α : H V}
  {E E' : Data (H V) K} {a a' : Papers (H V) K} {s s₀ : State (H V) K}
  {p : Keys (H V)} {g : Notebook (H V) K} {U : Sheet (H V) K}
def touch (d : Desk (H V) K) (i : H V) : H V → Bool
  | inl _ => false
  | inr j => decide ((if inr j = i then 1 else 0) -
      d.coeff i * (if inr j = d.source i then 1 else 0) ≠ 0)

def signal (d : Desk (H V) K) (i : H V) :=
  decide (0 < d.stamp i) && (touch d i i || touch d i (d.source i))

theorem touches {a : Desk (H V) K} (w : a.Plays E s univ p) (i : H V) (j : V) :
    touch a i (inr j) = true ↔ s.readout (unitVec K (inr j)) i ≠ 0 := by
  simp only [touch,decide_eq_true_eq,State.readout,w.side,w.coeff]
  simp [unitVec,Pi.single_apply,eq_comm]

theorem signal_ok {a : Desk (H V) K} (w : a.Plays E s univ p) (i : H V) :
    signal a i = true ↔ ∃ j : V, 0 < s.stamp i ∧ s.readout (unitVec K (inr j)) i ≠ 0 := by
  rw [signal,Bool.and_eq_true,Bool.or_eq_true,w.stamp,decide_eq_true_eq]
  constructor
  · rintro ⟨u,y⟩
    have t (j : H V) (e : touch a i j = true) :
        ∃ j : V, 0 < s.stamp i ∧ s.readout (unitVec K (inr j)) i ≠ 0 := by
      cases j with
      | inl => contradiction
      | inr j => exact ⟨j,u,(touches w i j).mp e⟩
    exact y.elim (t _) (t _)
  rintro ⟨j,u,e⟩
  refine ⟨u,?_⟩
  have v := (touches w i j).mpr e
  by_cases b : inr j = i
  · exact .inl (b ▸ v)
  by_cases h : inr j = a.source i
  · exact .inr (h ▸ v)
  simp [touch,b,h] at v

def strikes (d : Desk (H V) K) : List (H V) → Result Bool
  | [] => ⟨false,steps [.read,.jump,.write]⟩
  | i::l =>
    let q := strikes d l
    ⟨signal d i || q.value,q.cost+steps [
      .read,.read,.jump,.read,.read,.read,.read,.read,.read,.read,
      .jump,.read,.read,.jump,.read,.jump,.read,.read,.read,.read,
      .read,.read,.jump,.read,.jump,.read,.read,.mul,.mul,.add,
      .read,.jump,.read,.jump,.read,.read,.read,.jump,.read,.jump,
      .read,.read,.read,.read,.read,.read,.jump,.read,.jump,.read,
      .read,.mul,.mul,.add,.read,.jump,.read,.jump,.jump,.write]⟩

theorem strikes_ok (d : Desk (H V) K) (l : List (H V)) :
    ((strikes d l).value = true ↔ ∃ i ∈ l, signal d i) ∧
      (strikes d l).cost = 3+60*l.length := by
  induction l with
  | nil => simp [strikes,steps]
  | cons i l ih =>
    simp only [strikes,steps,List.length_nil,List.length_cons,Bool.or_eq_true,ih.1,ih.2]
    exact ⟨by simp,by omega⟩

end Watch

end
end FastLDMI.Gliding
