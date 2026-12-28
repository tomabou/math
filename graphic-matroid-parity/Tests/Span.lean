import GMP.Execution.Backing
import GMP.Execution.Materialize

/-!
# Exact memory span and unique interpretation after a sparse transcript

A transcript records the table calls and can stop at any prefix.
Each such prefix gives the same answers and events on the logical table,
preserves the original backing length, and leaves every cell past the
reserved range unchanged. We allow oversized initial storage in the
first result. The second uses the actual header and a range of exactly
three cells per possible index. The last starts with unanswered requests.
-/

namespace GMP.Execution.Span

open GMP.Cost GMP.Structures.Raw GMP.Execution.Stale

variable {a b c : Backing} {s t : Sparse} {cs : List Call} {es : List Event}

/-- The extent of an allocation and all cells beyond it are invariant.
A speculative read can still receive the total array access default. -/
structure Preserves (a b : Backing) : Prop where
  capacity : b.1 = a.1
  length : b.2.2.size = a.2.2.size
  outside : ∀ j, 3*a.1 ≤ j → b.2.2[j]? = a.2.2[j]?

private theorem Preserves.trans (h : Preserves a b) (g : Preserves b c) :
    Preserves a c := by
  refine ⟨g.capacity.trans h.capacity,g.length.trans h.length,?_⟩
  intro j hj
  exact (g.outside j (h.capacity.symm ▸ hj)).trans (h.outside j hj)

private theorem edit (old : s.Models a) (i v : ℕ) : Preserves a (Table.edit (a,i,v)).1 := by
  rw [← erase_val (Table.edit _),Table.edit_eq]
  by_cases hi : i < a.1
  · simp only [Sparse.update,Cost.lt,Cost.branch,hi,decide_true,ite_true,Cost.frame,
      GMP.Structures.Raw.put_eq]
    have valid : Valid a.1 a.2 := old.1.symm ▸ old.2.1
    have hit := valid.slot_lt hi
    refine ⟨rfl,by simp [store],?_⟩
    intro j hj
    have h0 : 3*i ≠ j := by omega
    have h1 : 3*i+1 ≠ j := by omega
    have h2 : 3*slot a.2 i+2 ≠ j := by omega
    simp only [store,Array.getElem?_setIfInBounds,h0,h1,h2,ite_false]
  simp only [Sparse.update,Cost.lt,Cost.branch,hi,decide_false,Bool.false_eq_true,
    ite_false,Cost.ret]
  exact ⟨rfl,rfl,fun _ _ => rfl⟩

private theorem reflectHistory (old : s.Models a) (steps : Stale.Physical a cs es b) :
    Preserves a b ∧ ∃ t : Sparse, t.Models b ∧ Logical s cs es t := by
  induction steps generalizing s with
  | stop => exact ⟨⟨rfl,rfl,fun _ _ => rfl⟩,s,old,.stop _⟩
  | lookup i _ ih =>
    obtain ⟨frame,u,new,chain⟩ := ih old
    refine ⟨frame,u,new,?_⟩
    simp only [Table.realizes_read old i]
    exact .lookup i chain
  | update i v _ ih =>
    obtain ⟨state,events⟩ := Table.realizes_write old i v
    obtain ⟨frame,u,new,chain⟩ := ih state
    refine ⟨(edit old i v).trans frame,u,new,?_⟩
    simp only [events]
    exact .update i v chain

variable (F : Type) [Field F] [DecidableEq F]

/-- Every concrete run determines a unique logical state, with agreement
on the answers and event lists of all future single reads. -/
theorem reflects (old : s.Models a) (steps : Table.actual F a cs es b) :
    Preserves a b ∧ ∃! t : Sparse, t.Models b ∧ Logical s cs es t ∧
      ∀ i, (Table.readCells F).eval (b,i) = Table.read (t,i) := by
  rw [Table.actual_eq] at steps
  obtain ⟨frame,u,new,chain⟩ := reflectHistory old steps
  exact ⟨frame,u,⟨new,chain,Table.readCells_eval F new⟩,fun _ h => h.1.unique new⟩

private theorem terminal {X : Type} {rd : X → ℕ → Log ℕ} {wr : X → ℕ → ℕ → Log X}
    {x y : X} (run : History rd wr x cs es y) :
    cs.foldl (fun q call => match call with
      | .read _ _ => q
      | .write i v => (wr q i v).1) x = y := by
  induction run with
  | stop => rfl
  | lookup _ _ ih => exact ih
  | update _ _ _ ih => exact ih

/-- For each initial choice of dirty cells, realizability is equivalent
in both directions. The unique backing always ends at the first free
address produced by the original reservation. -/
theorem exact_span (base n : ℕ) (cells : Array ℕ) (space : cells.size = 3*n) :
    let z := (Table.header F).eval (base,n)
    Logical (Table.make n).1 cs es t ↔
      ∃! b : Backing, Table.actual F (z.1.2.2.1,z.1.2.2.2,cells) cs es b ∧
        t.Models b ∧ b.1 = n ∧ b.2.2.size = 3*n ∧
        z.1.1 = z.1.2.1 + b.2.2.size ∧ z.2 = (Table.make n).2 := by
  rw [Table.header_eval]
  have old := Table.realizes_make n cells space
  constructor
  · intro chain
    obtain ⟨b,run,new⟩ := Stale.realize chain space
    rw [← Table.actual_eq F] at run
    have frame := (reflects F old run).1
    have size : b.2.2.size = 3*n := frame.length.trans space
    refine ⟨b,⟨run,new,frame.capacity,size,congrArg (base + ·) size.symm,rfl⟩,?_⟩
    intro b' h
    exact (terminal h.1).symm.trans (terminal run)
  rintro ⟨b,⟨run,new,_⟩,_⟩
  obtain ⟨_,u,⟨model,chain,_⟩,_⟩ := reflects F old run
  exact model.unique new ▸ chain

/-- Omit answers from the request sequence. A missing payload means
a read, and a present payload is the value to write. -/
def request : Call → ℕ × Option ℕ
  | .read i _ => (i,none)
  | .write i v => (i,some v)

/-- Sum of the call blocks alone. The header and the surrounding client
control are charged separately. No payload or stale value affects the sum. -/
def charge (n : ℕ) : List (ℕ × Option ℕ) → ℕ
  | [] => 0
  | (_,none) :: qs => 24 + charge n qs
  | (i,some _) :: qs => (if i < n then 36 else 2) + charge n qs

private theorem bill (chain : Logical s cs es t) :
    es.length = charge s.size (cs.map request) := by
  induction chain with
  | stop => rfl
  | lookup _ _ ih =>
    rw [List.length_append,ih]
    rfl
  | @update x _ _ _ i _ _ ih =>
    rw [List.length_append,ih]
    by_cases h : i < x.size
    · simp only [List.map_cons,request,charge,Table.write,choose,op,h,decide_true,ite_true]
      rfl
    simp only [List.map_cons,request,charge,Table.write,choose,op,h,decide_false,
      Bool.false_eq_true,ite_false]
    rfl

/-- Every actual transcript has the indicated price, including failed writes. -/
theorem charged (old : s.Models a) (steps : Table.actual F a cs es b) :
    es.length = charge a.1 (cs.map request) := by
  obtain ⟨_,_,⟨_,chain,_⟩,_⟩ := reflects F old steps
  rw [old.1]
  exact bill chain

/-- No feasible transcript has to be supplied. For arbitrary requests
the answers, events and logical result can be fixed before the choice
of physical representation. Each representation gives one final store. -/
theorem requests (s : Sparse) (qs : List (ℕ × Option ℕ)) :
    ∃ cs : List Call, ∃ es t, cs.map request = qs ∧ Logical s cs es t ∧
      es.length = charge s.size qs ∧
      ∀ a, s.Models a → ∃! b, Table.actual F a cs es b ∧ t.Models b ∧ Preserves a b := by
  obtain ⟨cs,es,t,same,chain⟩ :
      ∃ cs : List Call, ∃ es t, cs.map request = qs ∧ Logical s cs es t := by
    induction qs generalizing s with
    | nil => exact ⟨[],[],s,rfl,.stop _⟩
    | cons cmd _ ih =>
      obtain ⟨i,payload⟩ := cmd
      cases payload with
      | none =>
        obtain ⟨_,_,_,eq,tail⟩ := ih s
        refine ⟨_,_,_,?_,History.lookup i tail⟩
        exact congrArg (List.cons (i,none)) eq
      | some v =>
        obtain ⟨_,_,_,eq,tail⟩ := ih (Table.write (s,i,v)).1
        refine ⟨_,_,_,?_,History.update (x := s) i v tail⟩
        exact congrArg (List.cons (i,some v)) eq
  refine ⟨cs,es,t,same,chain,same ▸ bill chain,?_⟩
  intro a old
  obtain ⟨b,steps,new⟩ := Stale.follow chain old
  rw [← Table.actual_eq F] at steps
  exact ⟨b,⟨steps,new,(reflects F old steps).1⟩,
    fun _ h => (terminal h.1).symm.trans (terminal steps)⟩

#print axioms reflects
#print axioms exact_span
#print axioms charged
#print axioms requests

end GMP.Execution.Span
