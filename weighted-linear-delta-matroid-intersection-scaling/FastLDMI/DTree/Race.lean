import FastLDMI.DTree.Contest

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

/-! # The scalar shortest solver with its own original time function -/

open Arms.Dag MM Blocking.Emit
namespace Match
variable {P Q : Type} [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q]
    {p : Finset T} {q : Finset V} {t : Finset T} {s : Finset V}
    {α : P → T} {β : Q → V} {A : LDMI.Mat (Axes T V) K}

variable {m n : ℕ}
abbrev Ground (K : Type) (m n : ℕ) := LDMI.Mat (Axes (Fin m) (Fin n)) K


def race (m n : ℕ) := HI.Code.standard (.fin m ⟨0,1,0,0⟩) (.fin n ⟨1,0,0,0⟩)

variable [DecidableEq K]

def search (A : Ground K m n) : Result (Option (HI.Victory (Fin m) (Fin n))) :=
  let z := race m n
  ⟨z.solve A,(HI.Code.solve z K).time A⟩

theorem search_code (m n : ℕ) :
    HI.Code.Run (race m n) K (fun A : Ground K m n => (search A).value)
      (fun A => (search A).cost) :=
  (HI.Code.solve (race m n) K).run

theorem search_ok (A : Ground K m n) (a : Alt A) :
    HI.Correct A (search A).value ∧ (search A).cost ≤ 650000000*(m+n+1)^2 := by
  let z := race m n
  have d : z.real.len+1 ≤ HI.size (Fin m) (Fin n) (HI.Code.Bank (Fin n)) := by
    rw [Axis.length_eq]; exact HI.size.real
  have t := HI.Code.run_bound (z:=z) HI.Code.enough a d
  have l : HI.size (Fin m) (Fin n) (HI.Code.Bank (Fin n)) ≤ 6*(m+n+1) := by
    refine HI.Code.size_standard.trans ?_
    simp only [Axes,Fintype.card_sum,Fintype.card_fin]
    omega
  refine ⟨z.correct HI.Code.enough a,((HI.Code.solve z K).le A).trans ?_⟩
  rw [HI.Code.solveTime]
  have v := Nat.pow_le_pow_left l 2
  nlinarith [Nat.zero_le (m*n)]

def unpack (u : Index P) (v : Index Q) (α : P → T) (β : Q → V) :
    Option (HI.Victory P Q) → Result (Option (Win T V))
  | none => ⟨none,steps [.read,.jump,.write]⟩
  | some w =>
    let i := decode u α w.terminals
    let j := decode v β w.pairs
    ⟨some ⟨w.distance,i.value,j.value⟩,i.cost+j.cost+steps [.read,.jump,.read,.read,
      .read,.read,.jump,.read,.read,.read,.read,.jump,.read,.read,.read,.write,.write,
      .write,.write]⟩

omit [DecidableEq K] in
theorem unpack_ok (u : Index P) (v : Index Q) (a : Function.Injective α)
    (b : Function.Injective β) {w : Option (HI.Victory P Q)}
    (h : HI.Correct (restricted A α β) w) :
    Correct A (pool α) (pool β) (unpack u v α β w).value ∧
    (unpack u v α β w).cost ≤ 45+25*(u.len+v.len) := by
  cases w with
  | none => exact ⟨no_win a b h,by simp [unpack,steps];omega⟩
  | some w =>
    obtain ⟨r,m,t⟩ := decode_ok u α w.terminals a
    obtain ⟨s,n,k⟩ := decode_ok v β w.pairs b
    refine ⟨win a b h r s m n rfl,?_⟩
    simp only [unpack,steps,List.length_cons,List.length_nil]; omega

end Match

end
end FastLDMI.DTree
