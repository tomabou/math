import FastLDMI.DTree.Attempt

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

/-! # Named subproblems

The length argument supplied to each search is the size of the
packed array just produced. No list position is looked up during
matrix construction or decoding.
-/

open Arms.Dag MM Blocking.Emit
namespace Match
variable {P Q : Type} [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q]
    {p : Finset T} {q : Finset V} {t : Finset T} {s : Finset V}
    {α : P → T} {β : Q → V} {A : LDMI.Mat (Axes T V) K}

variable {m n : ℕ}

variable [DecidableEq K] {f : Access T V K} {γ : Fin m → T} {δ : Fin n → V}


def labels (l : List V) : Result (Fin l.length → V) :=
  let x := Seq.pack l
  have z : x.value.size = l.length :=
    (Array.length_toList ▸ congrArg List.length (Seq.pack_spec l).1)
  ⟨fun i => x.value[i.val]'(z.symm ▸ i.isLt),x.cost+steps [.read,.jump,.read,.write]⟩

omit [Fintype V] [DecidableEq V] in
theorem labels_ok (l : List V) :
    (labels l).value = l.get ∧ (labels l).cost = 15+15*l.length := by
  refine ⟨funext fun i => ?_,?_⟩
  · exact (Array.getElem?_eq_some_iff.mp (Seq.pack_get l i)).choose_spec
  change (Seq.pack l).cost+4 = _
  rw [(Seq.pack_spec l).2]
  omega

omit [Fintype V] in
theorem pool_eq (l : List V) : pool (labels l).value = l.toFinset := by
  rw [(labels_ok l).1]
  ext i; simp [pool,List.mem_iff_get]

def named (u : List T) (v : List V) (f : Access T V K) :=
  let i := labels u
  let j := labels v
  let t := attempt i.value j.value f
  (⟨t.value,i.cost+j.cost+t.cost+steps [.read,.jump,.read,.jump,.read,.read,
    .read,.read,.read,.jump,.write]⟩ : Result (Option (Win T V)))

theorem named_ok {u : List T} {v : List V}
    (a : u.Nodup) (b : v.Nodup) (s : Serves f A) (t : Alt A) :
    Correct A u.toFinset v.toFinset (named u v f).value ∧
    (named u v f).cost ≤ 701000000*(u.length+v.length+1)^2 := by
  have p : Function.Injective (labels u).value := by
    rw [(labels_ok u).1]; exact List.nodup_iff_injective_get.mp a
  have q : Function.Injective (labels v).value := by
    rw [(labels_ok v).1]; exact List.nodup_iff_injective_get.mp b
  obtain ⟨x,y⟩ := attempt_ok p q s t
  rw [pool_eq,pool_eq] at x
  refine ⟨x,?_⟩
  change (labels u).cost+(labels v).cost+(attempt (labels u).value (labels v).value f).cost+
    11 ≤ _
  rw [(labels_ok u).2,(labels_ok v).2]
  nlinarith [Nat.zero_le (u.length*v.length)]

end Match

end
end FastLDMI.DTree
