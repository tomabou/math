import GMP.Shell.Fill

/-!
# Retaining an array while producing a fresh copy

A read-only view is translated into an owned array for a consumer.
All entries have constant arity. Each index incurs a read, a write
and its own loop charge.
-/

namespace GMP.Panels.Kernel

open GMP.Cost GMP.Shell GMP.Reduction.ArrayCode

variable {E X F : Type} [Field F] [DecidableEq F]
  {q : E → Array X} (d : X)

def duplicate (a : Array X) : Run (Array X) :=
  Cost.bind (Cost.size a) fun n => fill d n fun i => Cost.read a i d

theorem duplicate_checked (v : View F q) (scalar : Scalar F X) :
    Checked F (fun e : E => keep e (duplicate d (q e))) := by
  unfold duplicate
  apply letKeep
  · exact .size v
  have read : Reads F (fun z : E × ℕ => fun i => Cost.read (q z.1) i d) :=
    .read scalar (.comp (.fst (.fst .arg)) v) (.snd .arg) (.lit scalar d)
  have full := checkedFill (E := E × ℕ) (n := Prod.snd) (d := fun _ => d)
    (.snd .arg) (.lit scalar d) read
  have proof := Checked.output full (Move.split (.fst (X := E)) .arg)
  exact proof

theorem duplicate_spec (a : Array X) :
    (duplicate d a).1 = a ∧ (duplicate d a).2 ≤ 5 + 8*a.size := by
  obtain ⟨sz,contents,price⟩ :=
    fill_spec (n := a.size) (c := 1) (g := fun i => Cost.read a i d) d (fun _ _ => le_rfl)
  simp only [duplicate,Cost.bind,Cost.size]
  refine ⟨?_,by omega⟩
  apply Array.ext_getElem?
  intro i
  by_cases h : i < a.size
  · rw [contents i h,Cost.read,Array.getElem?_eq_getElem h]
    rfl
  rw [Array.getElem?_eq_none (by omega),Array.getElem?_eq_none (by omega)]

end GMP.Panels.Kernel

