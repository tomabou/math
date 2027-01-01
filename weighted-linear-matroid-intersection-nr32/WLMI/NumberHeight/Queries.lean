import WLMI.NumberHeight.Tasks

/-! # All jobs obey the dot-product bound, independently of the accumulated vector -/
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 8192
namespace WLMI.ThreadBits.Indexing
open History Height Design Design.Power Model
open Twin (Value Instruction tree Link)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
  {N P R a b d h i j k l m n r u t : ℕ}
  {x y : V} {p q z : Twin.Tree}
set_option linter.unusedSectionVars false

theorem dot_safe (L : Laws C) (hp : 0 < P) (x : V) {a : List V}
    (i : ℕ) (hj : j ≤ 2^k) (ha : Valid C k a) :
    C.safe k (tree (dotCode (K:=K) hp).program) (.prod x (Request a i j)) := by
  apply L.unwind (fun w _ => Valid C k w) (C.free rfl) (C.free rfl)
  · threadOut C
    exact ha
  · intro u us y h
    exact ⟨dot_step L hp x u y a us i hj (h _ (List.mem_cons_self ..)),
      fun v hv => h _ (List.mem_cons_of_mem _ hv)⟩

abbrev message (C : Machine K) (a : Row K) : List V :=
  a.map fun u => .prod (.nat u.1) (C.code u.2)

abbrev pack (C : Machine K) (t : Tasks K P) : V :=
  .array fun q => Request (message C (t q).1) (t q).2.1 (t q).2.2

theorem tasks (L : Laws C) (hp : 0 < P) (x : V) (t : Tasks K P)
    (hj : ∀ q, (t q).2.2 ≤ 2^k) (ha : ∀ q, Valid C k (message C (t q).1)) :
    C.safe k (tree (tasksCode (K:=K) hp).program) (.prod x (pack C t)) := by
  apply L.option _ (fun _ => C.free rfl) (fun _ _ => C.free rfl)
  apply L.alarm
  apply C.table
  intro q
  apply C.seq (C.free rfl)
  simp only [Build.meter,Build.limit]
  threadOut C
  simp only [Value.read,dite_eq_left q.isLt]
  exact dot_safe L hp x (t q).2.1 (hj q) (ha q)

end WLMI.ThreadBits.Indexing
