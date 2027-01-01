import FastLDMI.Arms.TJ.Coat.Tagged

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Coat

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h m : V → V} {B : Matrix V V K} {A H : Site V K}
    {s t D : Finset V} {g f x y r : V → K} {i j a : V}
    {k n q c : ℕ} {F : TF.Book V K n} {p : Fin n} {E : TF.Engine V K}

variable {G : TF.Book V K n} {u : ℕ → Bool} {Y : Shield.Pins V}
open Shield

variable [DecidableEq K]

def blankTable (n : ℕ) (l : List V) : Measured (Pins V) :=
  ⟨blankPins V,steps [.read,.jump,.write,.write,.write] +
    n*steps [.read,.jump,.add,.write] + TF.emitCost l +
    l.length*steps [.write,.write]⟩

/-- The two tables in blankTable have lengths n and l.length. The first
loop initializes n owner pointers. The second traverses l and writes an
empty mask and pointer at each address. Only these slots are accessed. -/
def assign (d : Axis V) (D : Finset V) (m : V → V) (A : Site V K) (E : TF.Engine V K)
    (z : Pins V) : List V → Measured (Pins V)
  | [] => ⟨z,steps [.read,.jump,.read]⟩
  | i::l =>
    let y := assign d D m A E z l
    if i ∈ A.zone ∧ i ∈ D ∧ m i ∉ A.zone ∧ A.normal i = 0 then
      let k := impulse d A.zone E i
      ⟨register y.result i k.result,y.time+k.time+steps [
      .read,.jump,.read,.read,.jump,.read,.read,.jump,.read,.read,
      .jump,.read,.read,.jump,.read,.jump,.read,.jump,.write,.write,
      .write,.read,.jump,.read]⟩
    else ⟨y.result,y.time+steps [
      .read,.jump,.read,.read,.jump,.read,.read,.jump,.read,.read,
      .jump,.read,.read,.jump,.read,.jump]⟩

theorem assign_spec (d : Axis V) (x : Input h B A D m) (a : Stage h B A D m F E u c)
    (l : List V) :
    Tagged D m A F l (assign d D m A E (blankPins V) l).result ∧
    (assign d D m A E (blankPins V) l).time ≤ ((c+30)*A.zone.card+24)*l.length+3 := by
  induction l with
  | nil =>
    exact ⟨⟨by simp [assign,blankPins],by simp [assign,blankPins],by simp [assign,blankPins]⟩,
      by simp [assign,steps]⟩
  | cons i l ih =>
    rw [assign,List.length_cons,Nat.mul_add,Nat.mul_one]
    split
    next h =>
      obtain ⟨p,r,b⟩ := impulse_spec d a h
      refine ⟨?_,?_⟩
      · dsimp only
        rw [r]
        exact ih.1.add a.rule x.sparse h b
      change (assign d D m A E (blankPins V) l).time + (impulse d A.zone E i).time + 24 ≤ _
      have j := impulse_time d a i
      omega
    next h =>
      refine ⟨ih.1.ignore h,?_⟩
      change (assign d D m A E (blankPins V) l).time + 16 ≤ _
      omega

def pins (d : Axis V) (D : Finset V) (m : V → V) (A : Site V K) (E : TF.Engine V K) :=
  let t := Coordinates.order d A.zone
  let b := blankTable E.width t
  let y := assign d D m A E b.result t
  (⟨y.result,b.time+y.time+steps [.read,.read,.jump,.read,.jump]⟩ : Measured (Pins V))

theorem pins_spec (d : Axis V) (x : Input h B A D m) (a : Stage h B A D m F E u c) :
    Assigned D m A F (pins d D m A E).result ∧
    (pins d D m A E).time ≤ (c+100)*(A.zone.card+1)^2 := by
  obtain ⟨y,p⟩ := assign_spec d x a (Coordinates.order d A.zone)
  refine ⟨y.finish,?_⟩
  dsimp only [pins,blankTable]
  rw [TF.emitCost_eq,a.good.size]
  rw [Coordinates.length_order] at p ⊢
  simp only [steps,List.length_cons,List.length_nil]
  have g := a.rule.dim
  ring_nf at p ⊢
  omega

end Coat

end
end FastLDMI.Arms.TJ
