import FastLDMI.DTree.Readout

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

/-! # Entries with one-hot provisional responses, in constant time -/

inductive Tag (g : V → I) (T : Type)
  | pole (t : T)
  | hub (j : I)
  | atom (j : I) (i : Part g j)

namespace Tag
open Arms.Dag MM
variable {j : I} {b : Heads g}

def view (K : Type) [Field K] : Tag g T → Channel g T K
  | pole t => .pole t
  | hub j => .hub j
  | atom j i => .arm j (Star.unitVec K i)

def stop (a : Heads g) : Tag g T → Option V
  | pole _ => none
  | hub j => some (a j).val
  | atom j i => if i = a j then none else some i.val

def displacement (K : Type) [Field K] : Option V → V → K
  | none => 0
  | some i => Star.unitVec K i

def alert (K : Type) [Field K] (a : Heads g) : Tag g T → Tag g T → K
  | hub j,atom k i => if j = k ∧ i = a k then 1 else 0
  | _,_ => 0

def readF (F : Matrix T V K) (t : T) : Option V → K
  | some i => F t i
  | none => 0

def readB (B : Matrix V V K) : Option V → Option V → K
  | some i, some k => B i k
  | _,_ => 0

/-- Cost of looking up one contact. The two positions may be names
in a larger table. The price check is performed before the optional
matrix read. The same budget also covers a direct table lookup. -/
def contactSteps := steps [
  .read,.jump,.read,.jump,.read,.read,.read,.read,.read,.read,.write,.write,
  .read,.read,.read,.read,.read,.read,.add,.read,.jump,.read,.read,.read,
  .read,.read,.read,.read,.jump,.read,.read,.write]

def contact (B : Matrix V V K) (i j : Option V) : Result K :=
  ⟨readB B i j,contactSteps⟩

def gated {U : Type} (e : V → U) (q : U → ℤ) (B : Matrix U U K)
    (i j : Option V) : Result K :=
  ⟨match i,j with
    | some i,some j =>
      let x := e i
      let y := e j
      if q x + q y = 0 then B x y else 0
    | _,_ => 0,contactSteps⟩

omit [Fintype V] [DecidableEq V] in
theorem contact_gated {U : Type} (e : V → U) (q : U → ℤ) (B : Matrix U U K) :
    contact (tight (q ∘ e) (B.submatrix e e)) = gated e q B := by
  funext i j
  cases i <;> cases j <;> simp [contact,gated,readB,tight_apply]

def entry (a : Heads g) (E : Matrix T T K) (F : Matrix T V K) (B : Matrix V V K)
    (x y : Tag g T) : Result K :=
  let c := contact B (stop a x) (stop a y)
  let z := match x,y with
    | pole t,pole u => E t u
    | pole t,_ => readF F t (stop a y)
    | _,pole u => -(readF F u (stop a x))
    | _,_ => -c.value
  ⟨z-alert K a x y+alert K a y x,c.cost+steps [
    .read,.jump,.read,.jump,.read,.read,.read,.jump,.read,.write,
    .read,.jump,.read,.jump,.read,.read,.read,.jump,.read,.write,
    .read,.jump,.read,.jump,.read,.read,.read,.read,.add,.write,
    .read,.jump,.read,.jump,.read,.read,.jump,.read,.read,.read,.jump,.write,
    .read,.jump,.read,.jump,.read,.read,.jump,.read,.read,.read,.jump,.write,
    .read,.read,.add,.read,.add,.write]⟩

omit [Fintype V] [Fintype I] [Fintype T] [DecidableEq T] in
theorem pin_at (a : Heads g) (x : Tag g T) :
    Channel.pinAt a (view K x) = displacement K (stop a x) := by
  cases x with
  | pole _ => rfl
  | hub j => exact Channel.core_unit a j
  | atom j i =>
    by_cases e : i = a j
    · subst i; simp [view,Channel.pinAt,Channel.dir_atom_eq,stop,displacement]
    simp [view,Channel.pinAt,Channel.dir_atom_ne _ _ _ e,stop,e,displacement]

omit [Fintype V] [Fintype I] [Fintype T] [DecidableEq T] in
theorem bump_at (a : Heads g) (x y : Tag g T) :
    Channel.bump a (view K x) (view K y) = alert K a x y := by
  cases x <;> cases y <;> simp [view,Channel.bump,alert,Star.unitVec,Pi.single_apply,
    ite_and,eq_comm]

omit [Fintype T] [DecidableEq T] in
theorem f_at (F : Matrix T V K) (t : T) (i : Option V) :
    F t ⬝ᵥ displacement K i = readF F t i := by
  cases i <;> simp [displacement,readF]

theorem b_at (B : Matrix V V K) (i j : Option V) :
    displacement K i ⬝ᵥ B *ᵥ displacement K j = readB B i j := by
  cases i <;> cases j <;> simp [displacement,readB]

omit [Fintype I] [Fintype T] [DecidableEq T] in
theorem entry_val (a : Heads g) (E : Matrix T T K) (F : Matrix T V K)
    (B : Matrix V V K) (x y : Tag g T) :
    (entry a E F B x y).value = Channel.pair a E F B (view K x) (view K y) := by
  unfold Channel.pair
  rw [bump_at,bump_at]
  have p := pin_at (K:=K) a x
  have q := pin_at (K:=K) a y
  cases x <;> cases y <;> simp only [entry,view,contact] at p q ⊢ <;>
    simp only [p,q,f_at,b_at]

def point (b : Heads g) : Axes T I → Tag g T
  | inl t => pole t
  | inr (inl j) => hub j
  | inr (inr j) => atom j (b j)

omit [DecidableEq I] [DecidableEq T] [Fintype V] [Fintype T] [Fintype I] in
theorem point_view (b : Heads g) (i : Axes T I) :
    view K (point b i) = Channel.liftSignal (atoms K b) i := by
  rcases i with i|(i|i) <;> rfl

end Tag

end
end FastLDMI.DTree
