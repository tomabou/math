import FastLDMI.Blocking.Pipe.Scalar.ProbeDelayed

/-! A single backwards scan records the earliest surviving member of each old color. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag
open MM (Result Bound tabulate)
open Control Numeric Numeric.Power
noncomputable section

variable {V W D K : Type} [Field K] [DecidableEq K]
    {N m n k b c t h j i r q z ℓ C G L M a : ℕ} {x : Curve.Schedule} {d : Curve.Sizes}
    {θ : MM.Kernels} {u v : Fin N} {S P T R U H : Finset (Fin N)} {φ ψ : Fin N → Fin N}

namespace Recolor

def earliest (U T : Finset (Fin N)) (φ : Fin N → Fin N) :
    List (Fin N) → Result (Fin N → Option (Fin N))
  | [] =>
    let y := Activation.alloc N (none : Option (Fin N))
    ⟨y.value,readNode 0+callWith 2+y.cost+produce 1⟩
  | i::is =>
    let y := earliest U T φ is
    let c := readNode 2+callWith 4+y.cost+2*fetch1+2*test1
    if i ∈ U ∧ i ∈ T then
      ⟨Function.update y.value (φ i) (some i),c+fetch1+formNode 1+store1+produce 1⟩
    else ⟨y.value,c+produce 1⟩

theorem earliest_time (U T : Finset (Fin N)) (φ : Fin N → Fin N) (is : List (Fin N)) :
    (earliest U T φ is).cost ≤ is.length*32+4*N+14 := by
  induction is with
  | nil => simp only [earliest,Activation.alloc_eq,List.length_nil];scalar_charges
  | cons i is ih =>
    simp only [earliest,List.length_cons]
    split <;> scalar_charges

theorem earliest_empty (U T : Finset (Fin N)) (φ : Fin N → Fin N) (is : List (Fin N)) (i : Fin N)
    (h : ∀ j ∈ is, j ∉ fiber (U ∩ T) φ i) : (earliest U T φ is).value (φ i) = none := by
  induction is with
  | nil => simp [earliest,Activation.alloc_eq]
  | cons j is ih =>
    have y := ih (fun j m => h _ (.tail _ m))
    rw [earliest]
    split
    · rename_i e
      have d : φ i ≠ φ j := fun a => h j (.head _) (in_fiber.mpr ⟨mem_inter.mpr e,a.symm⟩)
      exact (Function.update_of_ne d _ _).trans y
    exact y

theorem earliest_seen (U T : Finset (Fin N)) (φ : Fin N → Fin N) (is : List (Fin N))
    (i j : Fin N) (ord : is.Pairwise (· < ·)) (h : j ∈ is)
    (a : j ∈ fiber (U ∩ T) φ i) (m : ∀ v ∈ fiber (U ∩ T) φ i, j ≤ v) :
    (earliest U T φ is).value (φ i) = some j := by
  induction is with
  | nil => contradiction
  | cons v is ih =>
    rcases List.mem_cons.mp h with rfl|h
    · obtain ⟨u,p⟩ := in_fiber.mp a
      rw [earliest,if_pos (mem_inter.mp u)]
      simp [Function.update_apply,p.symm]
    obtain ⟨e,g⟩ := List.pairwise_cons.mp ord
    rw [earliest]
    split
    · rename_i t
      have d : φ i ≠ φ v := fun z => (e _ h).not_ge
        (m v (in_fiber.mpr ⟨mem_inter.mpr t,z.symm⟩))
      exact (Function.update_of_ne d _ _).trans (ih g h)
    exact ih g h

end Recolor

end
end FastLDMI.Blocking.Tree
