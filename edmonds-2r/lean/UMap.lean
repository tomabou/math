import UCore

/-!
# Running the same controller along a field embedding

Mapping the input cells sends each newly written scalar to its image.
All tests give the same Boolean answers, so the interpreter visits
the same instructions in both fields. Height functions may differ.
-/
set_option autoImplicit false
namespace SymbolicRank.Uniform
variable {F L α : Type} [Field F] [Field L]

namespace Tape

def map (f : F →+* L) (s : Tape F) : Tape L := ⟨s.data.map f⟩

theorem size_map (s : Tape F) (f : F →+* L) :
    (s.map f).data.size = s.data.size := Array.size_map

theorem valid_map (s : Tape F) (f : F →+* L) (a : Slot) :
    (s.map f).valid a ↔ s.valid a := by
  cases a <;> simp [valid,size_map]

theorem read_map (s : Tape F) (f : F →+* L) (a : Slot) :
    (s.map f).read a = f (s.read a) := by
  cases a with
  | zero => exact (map_zero f).symm
  | one => exact (map_one f).symm
  | cell i =>
    simp only [read,map,Array.getElem?_map]
    simpa only [map_zero] using (Option.getD_map f 0 s.data[i]?)

theorem next_map (s : Tape F) (f : F →+* L) : (s.map f).next = s.next := by
  rw [next,size_map,next]

theorem map_push (s : Tape F) (f : F →+* L) (a : F) :
    (s.push a).map f = (s.map f).push (f a) := by
  simp only [map,push,Array.map_push]

end Tape

namespace Job
private theorem eval_map (op : Gate) (f : F →+* L) (a b : F) :
    op.eval (f a) (f b) = f (op.eval a b) := by
  cases op <;> simp [Gate.eval]

variable [DecidableEq F] [DecidableEq L] [Height F] [Height L]

theorem baseChange (p : Job α) (s : Tape F) (f : F →+* L) :
    (p.run (s.map f)).val = (p.run s).val ∧
    (p.run (s.map f)).cost = (p.run s).cost ∧
    ((p.run (s.map f)).safe ↔ (p.run s).safe) ∧
    (p.run (s.map f)).tape = (p.run s).tape.map f := by
  induction p generalizing s with
  | ret => simp [run]
  | gate op a b k ih =>
    have h := ih s.next (s.push (op.eval (s.read a) (s.read b)))
    simp only [run,Outcome.before,Tape.next_map,Tape.read_map,eval_map,
      ← Tape.map_push,Tape.valid_map,map_ne_zero]
    exact ⟨h.1,congrArg (6+·) h.2.1,and_congr_right (fun _ => h.2.2.1),h.2.2.2⟩
  | test a k ih =>
    have h := ih (decide (s.read a = 0)) s
    have same : decide ((s.map f).read a = 0) = decide (s.read a = 0) := by
      rw [decide_eq_decide,Tape.read_map,map_eq_zero]
    simp only [run,Outcome.before,Tape.valid_map,same]
    exact ⟨h.1,congrArg (4+·) h.2.1,and_congr_right (fun _ => h.2.2.1),h.2.2.2⟩
  | advance k ih =>
    have h := ih () s
    simp only [run,Outcome.before]
    exact ⟨h.1,congrArg (4+·) h.2.1,and_congr_right (fun _ => h.2.2.1),h.2.2.2⟩

/-- Only field gates allocate cells, at most one cell per charged instruction. -/
theorem cells_le (p : Job α) (s : Tape F) :
    (p.run s).tape.data.size ≤ s.data.size + (p.run s).cost := by
  induction p generalizing s with
  | ret => simp [run]
  | gate op a b k ih =>
    have h := ih s.next (s.push (op.eval (s.read a) (s.read b)))
    simp only [run,Outcome.before,Tape.push,Array.size_push] at h ⊢
    omega
  | test a k ih =>
    have h := ih (decide (s.read a = 0)) s
    simp only [run,Outcome.before]
    omega
  | advance k ih =>
    have h := ih () s
    simp only [run,Outcome.before]
    omega

end Job
end SymbolicRank.Uniform
