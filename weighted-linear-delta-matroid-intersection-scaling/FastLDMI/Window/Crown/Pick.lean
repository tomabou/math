import FastLDMI.Window.Crown.Ranked
import FastLDMI.Tier.Limited.Shear

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open MM Arms.Dag
noncomputable section
namespace Crown
variable {V K : Type} [DecidableEq V]
  {i j h k p : V} {C H J D : Finset V} {m g : V → V} {l z : List V}
  {n u : ℕ} {v : Axis V}
variable [Field K] {q : V → ℤ} {f : V → K} {r : Option V}

open Polar

variable [DecidableEq K]

def vote (q : V → ℤ) (f : V → K) : List V → Result (Option V)
  | [] => ⟨none,steps [.read,.jump,.write]⟩
  | i::l =>
    let a := vote q f l
    ⟨better q f i a.value,a.cost+steps [.read,.jump,.read,.read,.read,.read,.read,
      .jump,.read,.jump,.read,.read,.read,.read,.read,.read,.jump,.write,.write]⟩

omit [DecidableEq V] in
theorem voted (q : V → ℤ) (f : V → K) (h : l.Nodup) :
    Chosen l q f (vote q f l).value ∧ (vote q f l).cost ≤ 3+19*l.length := by
  induction l with
  | nil => simp [Chosen,vote,steps]
  | cons i l ih =>
    obtain ⟨p,d⟩ := List.nodup_cons.mp h
    obtain ⟨e,u⟩ := ih d
    exact ⟨e.better p,by simp only [vote,steps,List.length_cons,List.length_nil];omega⟩

def pick (q : V → ℤ) (f : V → K) (l : List V) (h : V) :=
  let a := vote q f l
  (⟨a.value.getD h,a.cost+steps [.read,.read,.jump,.read,.write]⟩ : Result V)

omit [DecidableEq V] in
theorem pick_ok (q : V → ℤ) (t : f ≠ 0) (p : l.Perm v.indices) (h : V) :
    let y := pick q f l h
    Final l q f y.value ∧ y.cost ≤ 8+19*v.len := by
  obtain ⟨a,b⟩ := voted q f (p.nodup_iff.mpr v.nodup)
  have n : l.length = v.len := p.length_eq
  refine ⟨?_,by simp only [pick,steps,List.length_cons,List.length_nil];omega⟩
  cases e : (vote q f l).value with
  | none =>
    rw [e] at a
    exact (t (funext fun i => a i (p.mem_iff.mpr (v.contains _)))).elim
  | some i =>
    rw [e] at a; simp only [pick,e,Option.getD_some];exact a

def norm (q : V → ℤ) (f : V → K) (h : V) (u : ℤ) :=
  Polar.trimFan q h u (Polar.divided h f)

omit [DecidableEq K] in
theorem picked (t : Major C m H) (w : l.Perm v.indices) (p : Final (OrderTape.sortBy (C \ H) l) q f h)
    (s : ∀ i, f i ≠ 0 → i ∈ C) (u : ℤ) :
    h ∈ C ∧ Pivots q f h ∧ Ranked (OrderTape.sortBy (C \ H) l) C m h q (norm q f h u) := by
  have a := (OrderTape.permutation l (C \ H)).trans w
  have y (i : V) : i ∈ OrderTape.sortBy (C \ H) l := a.mem_iff.mpr (v.contains _)
  refine ⟨s _ p.live,⟨p.live,fun j => p.floor j (y _)⟩,⟨⟨H,t,fun _ z _ e => sorted _ z e⟩,?_⟩⟩
  intro j _ g b
  refine p.last _ (y j) ?_ b.symm
  intro x; exact g (Polar.trim_zero _ _ _ (by simp [Polar.divided,x]))

end Crown

end
end FastLDMI.Gliding
