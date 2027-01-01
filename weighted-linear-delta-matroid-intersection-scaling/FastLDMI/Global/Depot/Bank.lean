import FastLDMI.Global.Depot.Supply

/-! # The complete deterministic storage layout -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Depot
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C D : Finset V} {N H R γ β : ℕ} {h i j : V} {e : U → V} {g : W → V} {k b c : U} {r w : W}
    {φ : V → K}  {u : Record U K} 
    {a : Axis U} {ω : Axis W} {v : Axis V} {s : Slots U} {X Y : Info V K} {y z : V → K}
    {t : U → K}
    {l : List V} {C' : Finset V} {f : V → ℕ} {m : V → V} 
    {J F : Matrix U U K}  {n : ℕ}


     {B' : Finset V} {l₀ : ℤ} {j' : V} {k₀ : ℕ}
    {d : Grid V W} {t₀ : ℕ} {pool : List W} {r₀ : W → V}


theorem bounds (v : Axis V) (γ : ℕ) (i : Fin (entries v γ).length) :
    0 < ((entries v γ).get i).2 ∧ ((entries v γ).get i).2 ≤ level (univ : Finset V) := by
  have t := List.get_mem (entries v γ) i
  obtain ⟨j,_,p⟩ := List.mem_flatMap.mp t
  rw [level,card_univ,← Axis.length_eq v]
  exact lanes_bounds p

theorem eq_sum {A : Type} (l : List A) (f : A → ℕ) :
    ∑ i : Fin l.length, f (l.get i) = (l.map f).sum := by
  let a : Axis (Fin l.length) := .fin _ ⟨0,0,0,0⟩
  have y : a.indices.toFinset = univ := eq_univ_of_forall fun i => List.mem_toFinset.mpr (a.contains i)
  rw [← y,List.sum_toFinset _ a.nodup]
  change ((List.finRange _).map (f ∘ l.get)).sum = _
  rw [← List.map_map,List.map_get_finRange]

theorem volume (v : Axis V) (γ : ℕ) (C : Finset V)
    (p : 0 < t₀) (y : t₀ ≤ level (univ : Finset V)) :
    (univ.filter (fun w => (grid v γ).owner w ∈ C ∧ (grid v γ).tier w = t₀)).card =
      C.card*(2*γ) := by
  have j : v.indices.toFinset = univ :=
    eq_univ_of_forall fun i => List.mem_toFinset.mpr (v.contains i)
  have q : t₀ ≤ v.len.log2+1 := by simpa [level,Axis.length_eq] using y
  rw [Finset.card_eq_sum_ones, sum_filter, Fintype.sum_sum_type]
  simp only [grid,Sum.elim_inl,Sum.elim_inr,p.ne',Ne.symm p.ne',and_false,ite_false,sum_const_zero,
    zero_add]
  change (∑ i, tally C t₀ ((entries v γ).get i)) = _
  rw [eq_sum,entries,register_sum v.indices v.nodup _ _ p q,j,univ_inter]

theorem adequate (v : Axis V) (γ : ℕ) : Stock γ (grid v γ) := by
  refine ⟨fun _ => rfl,fun _ => rfl,?_,?_,fun c _ => volume v γ c⟩
  · intro w z
    cases w with
    | inl i => rfl
    | inr i => exact ((bounds v γ i).1.ne' z).elim
  intro w
  cases w with
  | inl i => exact Nat.zero_le _
  | inr i => exact (bounds v γ i).2

end
end FastLDMI.Global.Depot
