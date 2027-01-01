import RArrays
import USimCode

/-! # Address decoding for the virtual tape

The length of the virtual tape determines the next virtual address.
For that reason a stored array records its exact length as well as
the image of every element. A virtual read distinguishes the two
literal wires and performs a checked lookup for a cell address.
-/

set_option autoImplicit false
namespace SymbolicRank.Indexed
open Uniform

def array {α : Type} (R : Image α) : Image (Array α) :=
  fun xs d => d.data.size = xs.size ∧ ∀ i (hi : i < xs.size), R xs[i] (d.atIdx i)

namespace array
variable {α : Type} {R : Image α} {xs : Array α} {d z : Word} {x : α}

theorem empty (R : Image α) : array R #[] (.vec #[]) :=
  ⟨rfl,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩

theorem push (h : array R xs d) (hx : R x z) : array R (xs.push x) (d.push z) := by
  refine ⟨?_,?_⟩
  · change (d.data.push z).size = (xs.push x).size
    simp [h.1]
  intro i hi
  rw [Array.size_push] at hi
  by_cases lt : i < xs.size
  · rw [Array.getElem_push_lt lt]
    have eq : (d.push z).atIdx i = d.atIdx i := by
      change ((d.data.push z)[i]?).getD _ = (d.data[i]?).getD _
      simp [Array.getElem?_push,h.1,lt.ne]
    rw [eq]
    exact h.2 i lt
  · have eq : i = xs.size := by omega
    subst i
    rw [Array.getElem_push_eq]
    change R x (((d.data.push z)[xs.size]?).getD (.wire 0))
    rw [Array.getElem?_push,h.1,if_pos rfl]
    exact hx

end array

section Stored
variable {E : Type} {γ : Env E} {X : E → Type} {R : ∀ w, Image (X w)}
    {xs : ∀ w, Array (X w)} {x : ∀ w, X w}

def Reads.arraySize (data : Reads γ (fun w => array (R w) (xs w))) :
    Num γ (fun w => (xs w).size) := by
  obtain ⟨d,hd⟩ := data
  exact ⟨.apply .size d .arg,fun w => congrArg Word.num (hd w).1⟩

def Reads.arrayPush (data : Reads γ (fun w => array (R w) (xs w)))
    (hx : Reads γ (fun w => R w (x w))) :
    Reads γ (fun w => array (R w) ((xs w).push (x w))) := by
  obtain ⟨d,hd⟩ := data
  obtain ⟨z,hz⟩ := hx
  exact ⟨.apply .push d z,fun w => (hd w).push (hz w)⟩

end Stored

/-- A realization of the four operations that depend on the chosen
representation of auxiliary scalars. The commands for an arithmetic
gate may depend on its fixed operation code. -/
structure SimPrimitives (rep : ∀ b, Image (Representation b)) : Type 1 where
  zero : ∀ {E : Type} {γ : Env E} {b : E → ℕ}, Num γ b →
    Reads γ (fun w => rep (b w) (Representation.zero (b w)))
  one : ∀ {E : Type} {γ : Env E} {b : E → ℕ}, Num γ b →
    Reads γ (fun w => rep (b w) (Representation.one (b w)))
  gate : ∀ {E : Type} {γ : Env E} {b : E → ℕ} (op : Gate)
    {x y : ∀ w, Representation (b w)}, Num γ b →
    Reads γ (fun w => rep (b w) (x w)) → Reads γ (fun w => rep (b w) (y w)) →
    Makes γ (fun w => Job.auxGate op (x w) (y w)) (fun w => rep (b w))
  test : ∀ {E : Type} {γ : Env E} {b : E → ℕ} {x : ∀ w, Representation (b w)},
    Num γ b → Reads γ (fun w => rep (b w) (x w)) →
    Makes γ (fun w => Job.auxTest (x w)) (fun _ => bit)

variable {E : Type} {γ : Env E} {b : E → ℕ}
    {rep : ∀ n, Image (Representation n)} {buf : ∀ w, Array (Representation (b w))}
    {a : E → Slot}

private def lookupTerm (d x z o : Term) : Term :=
  let kind := Term.apply .kind x .arg
  let i := Term.apply .pos x .arg
  .select (.apply .eq kind (.lit 0)) z
    (.select (.apply .eq kind (.lit 1)) o
      (.select (.apply .lt i (.apply .size d .arg)) (.apply .get d i) z))

/-- The default for an out-of-range cell is the represented zero,
including on branches outside the arithmetic safety invariant. -/
def SimPrimitives.buffered (ops : SimPrimitives rep)
    (hb : Num γ b) (data : Reads γ (fun w => array (rep (b w)) (buf w))) (ha : Wire γ a) :
    Reads γ (fun w => rep (b w) (Job.buffered (buf w) (a w))) := by
  obtain ⟨z,hz⟩ := ops.zero hb
  obtain ⟨o,ho⟩ := ops.one hb
  obtain ⟨d,hd⟩ := data
  obtain ⟨x,hx⟩ := ha
  refine ⟨lookupTerm d x z o,fun w => ?_⟩
  have ex : x.eval (γ w) = .wire (a w) := hx w
  cases e : a w with
  | zero =>
    simpa [lookupTerm,Term.eval_apply,Term.eval_select,Term.eval_arg,Term.eval_lit,
      ex,e,Prim.compute,Word.slot,Word.nat,Job.buffered] using hz w
  | one =>
    simpa [lookupTerm,Term.eval_apply,Term.eval_select,Term.eval_arg,Term.eval_lit,
      ex,e,Prim.compute,Word.slot,Word.nat,Job.buffered] using ho w
  | cell i =>
    have data := hd w
    by_cases lt : i < (buf w).size
    · simpa [lookupTerm,Term.eval_apply,Term.eval_select,Term.eval_arg,Term.eval_lit,
        ex,e,Prim.compute,Word.slot,Word.nat,Job.buffered,data.1,lt] using data.2 i lt
    · simpa [lookupTerm,Term.eval_apply,Term.eval_select,Term.eval_arg,Term.eval_lit,
        ex,e,Prim.compute,Word.slot,Word.nat,Job.buffered,data.1,lt,Nat.le_of_not_lt lt] using hz w

def Makes.readSim (ops : SimPrimitives rep)
    (hb : Num γ b) (data : Reads γ (fun w => array (rep (b w)) (buf w))) (ha : Wire γ a) :
    Makes γ (fun w => Job.readSim (buf w) (a w)) (fun w => rep (b w)) := by
  unfold Job.readSim
  refine (Makes.visit γ).bind ?_
  intro D δ σ pull _ _
  exact Makes.pure ((ops.buffered hb data ha).sub pull)

end SymbolicRank.Indexed
