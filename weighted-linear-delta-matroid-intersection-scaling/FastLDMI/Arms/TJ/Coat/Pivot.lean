import FastLDMI.Arms.TJ.Repivot
import FastLDMI.Arms.TJ.Coat.Label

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

def choose (D : Finset V) (A : Site V K) : List V → Measured V
  | [] => ⟨A.pivot,steps [.read,.jump,.read]⟩
  | i::l =>
    let x := choose D A l
    ⟨if i ∈ D ∧ A.normal i ≠ 0 then i else x.result,
      x.time+steps [.read,.jump,.read,.read,.jump,.read,.read,.jump,.read,.jump]⟩

theorem choose_ok (x : Input h B A D m) (l : List V) (t : ∀ i ∈ l, i ∈ A.zone) :
    Turn A (choose D A l).result ∧
    (∀ i ∈ l, i ∈ D → A.normal i ≠ 0 → (choose D A l).result = i) ∧
    (choose D A l).time = 10*l.length+3 := by
  induction l with
  | nil =>
    refine ⟨⟨x.active.mem,?_⟩,by simp,rfl⟩
    rw [choose]
    dsimp only
    rw [x.active.one]
    exact one_ne_zero
  | cons i l ih =>
    obtain ⟨a,b,e⟩ := ih (fun _ z => t _ (.tail _ z))
    rw [choose]
    have w := t _ (.head _)
    refine ⟨?_,?_,?_⟩
    · dsimp only
      split
      next z => exact ⟨w,z.2⟩
      exact a
    · intro j z u g
      dsimp only
      split
      next y => exact x.single _ (t _ z) u g _ w y.1 y.2
      next y =>
        rcases List.mem_cons.mp z with rfl|k
        · exact (y ⟨u,g⟩).elim
        exact b _ k u g
    change (choose D A l).time+10 = _
    rw [e,List.length_cons];omega

def pivot (d : Axis V) (D : Finset V) (A : Site V K) :=
  (choose D A (Coordinates.order d A.zone)).result

theorem pivot_ok (x : Input h B A D m) (d : Axis V) :
    Turn A (pivot d D A) ∧
    (∀ i ∈ A.zone, i ∈ D → A.normal i ≠ 0 → pivot d D A = i) ∧
    (choose D A (Coordinates.order d A.zone)).time = 10*A.zone.card+3 := by
  simpa [pivot] using choose_ok x (Coordinates.order d A.zone)
    (fun _ h => Coordinates.mem_order.mp h)

end Coat

end
end FastLDMI.Arms.TJ
