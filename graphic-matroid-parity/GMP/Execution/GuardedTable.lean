import GMP.Execution.Materialize
import GMP.Execution.Protect

/-!
# Sparse calls implemented with guarded scalar instructions

A guarded history records the answer to each read, all write requests
and the ordered events of the physical code. Each executed call carries
its own proof that the attempted scalar operations are defined. An old
position can be arbitrary, including one outside the backing array.
-/

namespace GMP.Execution

open GMP.Cost Stale

/-- Only the branch taken by the protected program contributes events.
The state passed to the next call is the output of that same run. -/
inductive Table.Guarded (F : Type) [Field F] [DecidableEq F] :
    Backing → List Call → List Event → Backing → Prop where
  | stop (a : Backing) : Table.Guarded F a [] [] a
  | lookup {a b cs fs} (i : ℕ) (ok : (Table.readCells F).protect.Defined (a,i))
      (tail : Table.Guarded F a cs fs b) :
      Table.Guarded F a (.read i ((Table.readCells F).protect.eval (a,i)).1 :: cs)
        (((Table.readCells F).protect.eval (a,i)).2 ++ fs) b
  | update {a b cs fs} (i v : ℕ) (ok : (Table.writeCells F).protect.Defined (a,i,v))
      (tail : Table.Guarded F ((Table.writeCells F).protect.eval (a,i,v)).1 cs fs b) :
      Table.Guarded F a (.write i v :: cs)
        (((Table.writeCells F).protect.eval (a,i,v)).2 ++ fs) b

variable {F : Type} [Field F] [DecidableEq F]
  {a b : Backing} {cs : List Call} {es fs : List Event}

/-- Forgetting the checks gives exactly the ordinary history relation
instantiated with the two protected evaluators. -/
theorem Table.Guarded.history (h : Table.Guarded F a cs fs b) :
    History (fun d i => (Table.readCells F).protect.eval (d,i))
      (fun d i v => (Table.writeCells F).protect.eval (d,i,v)) a cs fs b := by
  induction h with
  | stop => exact .stop _
  | lookup i _ _ ih => exact .lookup i ih
  | update i v _ _ ih => exact .update i v ih

/-- Protect every call, keeping every intermediate read answer and the
same final backing store. No condition on the requested indices is needed. -/
theorem Table.protect_history (F : Type) [Field F] [DecidableEq F]
    (h : Table.actual F a cs es b) :
    ∃ fs, Table.Guarded F a cs fs b ∧ fs.length ≤ 5 * es.length := by
  induction h with
  | stop => exact ⟨[],.stop _,le_rfl⟩
  | @lookup d e calls events i _ ih =>
    obtain ⟨rest,next,bound⟩ := ih
    obtain ⟨ok,eq,cost⟩ := (Table.readCells F).protect_spec (d,i)
    refine ⟨((Table.readCells F).protect.eval (d,i)).2 ++ rest,?_,?_⟩
    · rw [← eq]
      exact .lookup i ok next
    rw [List.length_append,List.length_append,Nat.mul_add]
    exact Nat.add_le_add cost bound
  | @update d e calls events i v _ ih =>
    obtain ⟨rest,next,bound⟩ := ih
    obtain ⟨ok,eq,cost⟩ := (Table.writeCells F).protect_spec (d,i,v)
    rw [← eq] at next
    refine ⟨_,.update i v ok next,?_⟩
    rw [List.length_append,List.length_append,Nat.mul_add]
    exact Nat.add_le_add cost bound

/-- The bound includes the protected reservation. Starting from any
contents of the requested length, the guarded physical implementation
follows the whole logical transcript and preserves its final meaning. -/
theorem Table.implement_protected (F : Type) [Field F] [DecidableEq F]
    (base n : ℕ) (cells : Array ℕ) (space : cells.size = 3*n)
    {last : Sparse} (h : Logical (Table.make n).1 cs es last) :
    let z := (Table.header F).protect.eval (base,n)
    (Table.header F).protect.Defined (base,n) ∧
      z.1 = (base + cells.size,base,n,0) ∧
      ∃ b fs, Table.Guarded F (z.1.2.2.1,z.1.2.2.2,cells) cs fs b ∧
        Table.actual F (z.1.2.2.1,z.1.2.2.2,cells) cs es b ∧
        Sparse.Models last b ∧
        (z.2 ++ fs).length ≤ 5 * ((Table.make n).2 ++ es).length := by
  obtain ⟨_,_,events,b,steps,valid⟩ := Table.implement F base n cells space h
  obtain ⟨fs,guarded,bound⟩ := Table.protect_history F steps
  obtain ⟨ok,eq,cost⟩ := (Table.header F).protect_spec (base,n)
  dsimp only
  rw [eq]
  refine ⟨ok,?_,b,fs,guarded,steps,valid,?_⟩
  · rw [Table.header_eval,space]
  rw [List.length_append,List.length_append,Nat.mul_add]
  rw [events] at cost
  exact Nat.add_le_add cost bound

end GMP.Execution

