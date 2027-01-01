import FastLDMI.Audit.Field.Address

/-!
An array construction can write into arbitrary old memory. The index
list describes a run, while the store updates use consecutive scalar
addresses. The comparison, index transfer, write and increment in one
iteration correspond to the four non-body events of Execution.write.
-/
namespace FastLDMI.Audit.FieldCheck.Address
open LDMI

variable {K W I A B : Type} {d : Axis I} {o : Ops K W}

abbrev Buffer (A : Type) := ℕ → Option A

def fill (p : I → Counted B) : List I → ℕ → Buffer B → MM.Result (Buffer B)
  | [],_,mem => ⟨mem,1⟩
  | i::is,j,mem =>
    let a := p i
    let r := fill p is (j+1) (Function.update mem j (some a.value))
    ⟨r.value,1+1+a.time+1+1+r.cost⟩

theorem before (p : I → Counted B) (l : List I) {i j : ℕ} (h : i < j) (m : Buffer B) :
    (fill p l j m).value i = m i := by
  induction l generalizing j m with
  | nil => rfl
  | cons x l ih =>
    rw [fill]
    exact (ih (j := j+1) (by omega) _).trans (Function.update_of_ne h.ne _ _)

variable {q : A × I → B} {p : Code o q} {x : A} {l : List I}
  {w : I → B} {t : Execution Unit} {j : ℕ}

theorem contents (a : l.map d.address = List.range' j l.length)
    (v : Writes (fun i r => p.Exec (x,i) r) w l t) (m : Buffer B) (i : I) (h : i ∈ l) :
    (fill (fun i => p.run (x,i)) l j m).value (d.address i) = some (w i) := by
  induction l generalizing j m t with
  | nil => simp at h
  | cons y l ih =>
    rw [List.map_cons,List.length_cons,List.range'_succ,List.cons.injEq] at a
    rw [Writes] at v
    obtain ⟨r,t,g,b,c,rfl⟩ := v
    rw [fill]
    rcases List.mem_cons.mp h with rfl|e
    · simp only [a.1]
      rw [before _ _ (Nat.lt_succ_self _),Function.update_self,Code.run_eq g,b]
      rfl
    · exact ih a.2 c _ e

theorem ticks (v : Writes (fun i r => p.Exec (x,i) r) w l t) (m : Buffer B) (j : ℕ) :
    (fill (fun i => p.run (x,i)) l j m).cost = t.trace.length := by
  induction l generalizing j m t with
  | nil =>
    rw [Writes] at v
    subst t
    rfl
  | cons y l ih =>
    rw [Writes] at v
    obtain ⟨r,t,g,_,c,rfl⟩ := v
    simp only [fill,ih c,Code.run_eq g,Execution.count,Execution.write,List.length_append,
      List.length_cons,List.length_nil]

end FastLDMI.Audit.FieldCheck.Address
