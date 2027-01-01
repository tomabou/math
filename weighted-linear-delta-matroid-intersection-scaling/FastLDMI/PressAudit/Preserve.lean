import FastLDMI.PressAudit.Writes

/-! One-column writes preserve the not-yet-visited columns and all unlisted entries. -/

namespace FastLDMI.PressAudit
open LDMI Steps
open scoped Matrix

noncomputable section
variable {V U W H K A B : Type}

open Global Global.Finder
variable [DecidableEq U] [DecidableEq W]

/-- The updated column has the same fixed index and leaves other
columns in the same backing matrix unmodified. -/
def Preserves (x y : Column U W K) :=
  y.atCol = x.atCol ∧ ∀ j, j ≠ x.atCol → ∀ i, y.matrix i j = x.matrix i j

omit [DecidableEq U] [DecidableEq W] in
theorem Preserves.trans {x y z : Column U W K} (h : Preserves x y) (k : Preserves y z) :
    Preserves x z := by
  refine ⟨k.1.trans h.1,fun j e i => ?_⟩
  exact (k.2 j (by rwa [h.1]) i).trans (h.2 j e i)

theorem one (x : Column U W K) (p : U × K) : Preserves x (write p x).value :=
  ⟨rfl,fun j e i => x.disjoint p.1 p.2 j e i⟩

theorem pair (x : Column U W K) (p : Press.Pairing U K) :
    Preserves x (update p x).value :=
  (one x p.2).trans (one _ p.1)

theorem many (x : Column U W K) (l : List (Press.Pairing U K)) :
    Preserves x (roll l (fun i => charge (Pulse.ref i)) x update).value := by
  induction l with
  | nil => exact ⟨rfl,fun _ _ _ => rfl⟩
  | cons i l ih =>
    rw [roll]
    exact ih.trans (pair _ i)

variable [Field K]

theorem kept (D : Press.Layout V U) (η : V → K) (δ : Bool) (x : Column U W K)
    (y : V → K) (r : K) (l : List V) :
    Preserves x (keep D η δ x y r l).value :=
  many x (records D η δ x y r l).value

omit [DecidableEq W] in
theorem untouched (D : Press.Layout V U) (η : V → K) (δ : Bool) (x : U → K)
    (y : V → K) (r : K) (l : List V) (j : U)
    (e : ∀ i ∈ l, j ≠ D.live i ∧ j ≠ D.archive i) :
    (Press.keep D η δ x y r l).val j = x j := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨a,b⟩ := e i List.mem_cons_self
    have t := ih fun h m => e h (List.mem_cons_of_mem i m)
    have step : (Press.keep D η δ x y r (i :: l)).val =
        Function.update (Function.update (Press.keep D η δ x y r l).val
          (D.archive i) (if δ then 0 else x (D.live i))) (D.live i)
          (if δ then x (D.archive i) else y i - η i * r) := by cases δ <;> rfl
    rw [step]
    rw [Function.update_of_ne a,Function.update_of_ne b,t]

end
end FastLDMI.PressAudit
