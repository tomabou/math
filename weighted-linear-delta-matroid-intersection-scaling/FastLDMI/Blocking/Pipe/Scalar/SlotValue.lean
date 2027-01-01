import FastLDMI.Blocking.Pipe.Scalar.SlotSetup

/-! The seven initial parallel arrays realize the memo handles, public mask and delayed-reader index. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
noncomputable section
variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X}
    {c : Machine I X}

variable [Fintype I] [Fintype X] {w : Zone I X K}
    {P Q R J B₁ B₂ : Type} {m n t u : ℕ}
    {f : P → Q} {g : P → R} {h : P → J}

variable (w : Zone I X K)

open Control
variable {μ : List X} {hs : List (Finset I)} {width depth cap : ℕ}
    {D : Type} {p : I → I}

namespace Slot

theorem clear_cost (xs : List X) :
    (clear (I:=I) (K:=K) xs).cost ≤ xs.length*35+6 := by
  induction xs with
  | nil => simp only [clear];scalar_charges
  | cons a xs ih => simp only [clear,List.length_cons];scalar_charges

theorem install_cost (m : X → Slot I X K) (xs : List I) :
    (install w m xs).cost ≤ xs.length*45+6 := by
  induction xs with
  | nil => simp only [install];scalar_charges
  | cons i xs ih => simp only [install,List.length_cons];scalar_charges

theorem seed_cost : (seed w).cost ≤ w.size*50 := by
  have h := clear_cost (I:=I) (K:=K) w.dex.indices
  have g := install_cost w (clear w.dex.indices).value w.dia.indices
  simp only [seed,Zone.size,Axis.len]
  scalar_charges

def bitTable (g : X → Bool) : Finset X := {a | g a = true}

def asBook (m : X → Slot I X K) : Memo X I K :=
  ⟨bitTable (fun a => (m a).used),fun a => (m a).value,fun a => (m a).key,
    fun a => (m a).mask⟩

def asTape (m : X → Slot I X K) (μ : List X) : ActiveTape X I K :=
  ⟨asBook m,bitTable (fun a => (m a).listed),0,μ⟩

def asCold (m : X → Slot I X K) := fun a => (m a).cold
def asBill (m : X → Slot I X K) := fun a => (m a).bill

theorem on_row (o : Function.Injective w.plan.ord) (i : I) :
    (seed w).value (w.plan.ord i) = filled w i := by
  rw [seed_value w o,rowTable_get o]

theorem off_row (o : Function.Injective w.plan.ord) (a : X)
    (h : ¬ ∃ i, w.plan.ord i = a) : (seed w).value a = blank a := by
  rw [seed_value w o,rowTable,dif_neg h]

theorem used_eq (o : Function.Injective w.plan.ord) :
    bitTable (fun a => ((seed w).value a).used) = w.active := by
  ext a
  by_cases h : ∃ i, w.plan.ord i = a
  · obtain ⟨i,rfl⟩ := h
    simp [bitTable,on_row w o,filled,Zone.active,mem_image_of_mem,o.eq_iff]
  · have r : a ∉ w.active := fun t =>
      (mem_image.mp t).elim fun i p => h ⟨i,p.2⟩
    simp only [bitTable,mem_filter,off_row w o a h,blank,r];simp

theorem listed_eq (o : Function.Injective w.plan.ord) :
    bitTable (fun a => ((seed w).value a).listed) = w.publicNames := by
  ext a
  by_cases h : ∃ i, w.plan.ord i = a
  · obtain ⟨i,rfl⟩ := h
    simp [bitTable,on_row w o,filled,Zone.publicNames,o.eq_iff]
  · have r : a ∉ w.publicNames := fun t =>
      (mem_image.mp t).elim fun i p => h ⟨i,p.2⟩
    simp only [bitTable,mem_filter,off_row w o a h,blank,r];simp

theorem cold_eq (o : Function.Injective w.plan.ord) :
    asCold (seed w).value = frozen w.plan := by
  funext a
  simp only [asCold,seed_value w o,frozen,rowTable]
  split <;> rfl

theorem bill_eq (o : Function.Injective w.plan.ord) :
    asBill (seed w).value = invoice w.plan w.T := by
  funext a
  simp only [asBill,seed_value w o,invoice,rowTable]
  split <;> rfl

theorem book_eq (o : Function.Injective w.plan.ord) :
    asBook (seed w).value = strip (w.plan.baseTable w.T w.matrix) := by
  rw [asBook,used_eq w o]
  simp only [strip,Machine.baseTable,Zone.active]
  congr 1 <;> funext a <;> simp only [seed_value w o,rowTable] <;> split <;> rfl

end Slot

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
