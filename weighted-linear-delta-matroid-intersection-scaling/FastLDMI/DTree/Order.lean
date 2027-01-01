import FastLDMI.DTree.Chain
import FastLDMI.DTree.Minimal

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

/-! # The set of processed children

The heavy child is processed first even if its current choice is
empty and its subtree is unmarked. This extra call is covered by
the term independent of the output.
-/

open Arms.Dag Arms.Finish MM
namespace Online
open Slots
variable {R : Type} [Fintype R] [DecidableEq R] {d w : Finset I} {j : I}
    {b s m n : ℕ} {g₀ : Kernels} {ε S T' C D : ℝ} {l : List I}
    {c : Slots.Chart g T K R}

variable {p : Layout g T R} {x y : State g T K R}

variable {z : Heads g} {ψ : R → V} {k : I}

structure Plan (I : Type) where
  action : Finset I
  lights : Finset I
  order : List I

def agenda (j : I) (a z : Heads g) (w : Finset I) := insert j (active a z ∪ w)

def schedule (u : Index I) (j : I) (a z : Heads g) (w : Finset I) : Result (Plan I) :=
  let d := u.fill false fun i => ⟨decide (i = j ∨ z i ≠ a i ∨ i ∈ w),
    steps [.read,.read,.jump,.read,.read,.read,.read,.jump,.read,.read,.jump,.write]⟩
  let m := u.fill false fun i => ⟨if i = j then false else d.value i,
    steps [.read,.read,.jump,.read,.read,.write]⟩
  let l := Blocking.Emit.Seq.select (fun i => ⟨m.value i,steps [.read,.read,.write]⟩) u.list
  ⟨⟨Blocking.Emit.bits d.value,Blocking.Emit.bits m.value,l.value⟩,d.cost+m.cost+l.cost+steps
    [.read,.read,.jump,.read,.read,.read,.write,.read,.read,.jump,.read,.read,.read,
      .write,.write,.write]⟩

omit [Fintype V] in
theorem schedule_ok (u : Index I) (j : I) (a z : Heads g) (w : Finset I) :
    let d := agenda j a z w
    let x := schedule u j a z w
    x.value.action = d ∧ x.value.lights = d.erase j ∧ x.value.order.Nodup ∧
      x.value.order.toFinset = d.erase j ∧ x.cost ≤ 35+45*u.len := by
  let f := fun i => (⟨decide (i = j ∨ z i ≠ a i ∨ i ∈ w),12⟩ : Result Bool)
  let m₀ := u.fill false fun i => ⟨if i = j then false else (u.fill false f).value i,6⟩
  let m := m₀.value
  have r : m = Function.update (u.fill false f).value j false ∧ m₀.cost ≤ 8+13*u.len :=
    by
      unfold m m₀
      apply Index.fill_spec (n:=6)
      · intro i
        by_cases n : i = j
        · subst i; simp
        rw [Function.update_of_ne n]; simp [n]
      exact fun _ => le_rfl
  obtain ⟨h,t⟩ := u.fill_spec (n:=12) false f _ (fun _ => rfl) (fun _ => le_rfl)
  have e : Blocking.Emit.bits (u.fill false f).value = agenda j a z w := by
    ext i; rw [h]; simp [agenda,f]
  have p : Blocking.Emit.bits m = (agenda j a z w).erase j := by
    rw [← e,r.1]
    ext i; by_cases n : i = j <;> simp [n]
  obtain ⟨k,q⟩ := Blocking.Emit.Seq.select_le (T:=3) (fun i => ⟨m i,3⟩)
    u.list _ (fun _ => rfl) (fun _ => le_rfl)
  refine ⟨e,p,?_,?_,?_⟩
  · change (Blocking.Emit.Seq.select (fun i => ⟨m i,3⟩) u.list).value.Nodup
    rw [k]; exact u.nodup.filter _
  · change (Blocking.Emit.Seq.select (fun i => ⟨m i,3⟩) u.list).value.toFinset = _
    rw [k,← p]
    ext i; simp [u.contains]
  change (u.fill false f).cost+m₀.cost+(Blocking.Emit.Seq.select (fun i => ⟨m i,3⟩) u.list).cost+16 ≤ _
  unfold Index.len at *
  omega

omit [Fintype V] in
theorem agenda_quiet (K : Type) [Field K] (j : I) (a z : Heads g) (w : Finset I) :
    Quiet a (atoms K z) (agenda j a z w) := by
  intro i n
  have r : z i = a i := by by_contra h; exact n (by simp [agenda,h])
  rw [atoms,r]

end Online

end
end FastLDMI.DTree
