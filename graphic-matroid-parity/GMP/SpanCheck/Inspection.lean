import GMP.SpanCheck.Criterion
import GMP.Screen.Find
import GMP.Screen.Labels

/-!
# Inspect all endpoints in the final disjoint set forest

The scan visits the original labels once. Each visit uses the same four
parent walks as a greedy trial. Only the Boolean accumulator changes.
-/

namespace GMP.SpanCheck

open GMP.Execution GMP.Reduction.ArrayCode GMP.Screen

abbrev Forest := (GMP.Input × ℕ) × Greedy.Working
abbrev Cursor := Forest × Bool

private def together : T (Bool × Pair) Bool :=
  .bind (.idx .eq (.fst (.fst (.snd .arg))) (.snd (.fst (.snd .arg)))) <|
  .bind (.idx .eq (.fst (.snd (.snd (.fst .arg)))) (.snd (.snd (.snd (.fst .arg))))) <|
  .bind (.conj (.fst (.fst (.fst .arg))) (.snd (.fst .arg))) <|
  .conj (.snd .arg) (.snd (.fst .arg))

private theorem together_run (b : Bool) (p : Pair) :
    val together (b,p) =
      ((b && decide (p.1.1 = p.1.2)) && decide (p.2.1 = p.2.2),7) := rfl

def visit : P (ℕ × Cursor) Cursor :=
  .bind (.input (.pair (.snd (.fst (.fst (.fst (.snd .arg))))) (.fst .arg)) labels) <|
  .pipe (locate (.fst (.fst (.snd (.fst (.snd (.fst .arg)))))) (.snd .arg)) <|
  .bind (.input (.pair (.snd (.snd (.fst (.fst .arg)))) (.snd .arg)) together) <|
  .value (.split (.comp .fst (.comp .fst (.comp .snd .fst))) .arg)

def inspectAll : P Forest Cursor :=
  .input (.save .bit (flag true)) (.loop (.snd (.fst (.fst .arg))) visit)

variable {n m : ℕ} {G : Instance (Fin n) (Fin m)} {J : Finset (Fin m)}
    {c : Greedy.Color n} {d : Cells}

/-- The whole greedy state survives the visit. -/
theorem visit_spec (h : Greedy.Valid c d) (p : Fin m) (a : Array Bool) (b : Bool) :
    let w : Forest := ((GMP.encode G,m),d,a)
    let z := run visit (p.val,w,b)
    z.1.1 = w ∧
      (z.1.2 = true ↔ b = true ∧
        ∀ t, c (G.edge (p,t)).1 = c (G.edge (p,t)).2) ∧
      z.2 ≤ 42+28*Time.width n := by
  obtain ⟨roots,cost⟩ := h.locate_spec (G.edge (p,false)) (G.edge (p,true))
  simp only [visit,run_bind,val_input,ReadView.run,labels_run,readPair_eq,raw,run_pipe,
    locate_run,keep,Cost.bind,roots,together_run,run_value,Transfer.run,Cost.ret]
  refine ⟨trivial,?_,by omega⟩
  simp only [Bool.and_eq_true,decide_eq_true_eq,pairIndex,edgeIndex,Greedy.colors,
    ← Fin.ext_iff,Bool.forall_bool,and_assoc]

theorem inspect_spec (w : Forest) (env : w.1 = (GMP.encode G,m))
    (h : Greedy.Snapshot G J w.2) :
    (run inspectAll w).1.1 = w ∧
      ((run inspectAll w).1.2 = true ↔ Spans G J) ∧
      (run inspectAll w).2 ≤ 1 + m*(44+28*Time.width n) := by
  obtain ⟨⟨_,_⟩,d,a⟩ := w
  cases env
  obtain ⟨_,c,s⟩ := h
  let w : Forest := ((GMP.encode G,m),d,a)
  let ok (i : ℕ) (x : Cursor) := x.1 = w ∧
    (x.2 = true ↔ ∀ e : Fin m × Bool, e.1.val < i → c (G.edge e).1 = c (G.edge e).2)
  have zero : ok 0 (w,true) := by simp [ok]
  have next (i : ℕ) (hi : i < m) (x : Cursor) (hx : ok i x) :
      ok (i+1) (run visit (i,x)).1 ∧ (run visit (i,x)).2 ≤ 42+28*Time.width n := by
    rcases x with ⟨y,b⟩
    obtain ⟨rfl,prior⟩ := hx
    let p : Fin m := ⟨i,hi⟩
    obtain ⟨same,hit,bound⟩ := visit_spec (G := G) s.valid p a b
    refine ⟨⟨same,hit.trans ?_⟩,bound⟩
    constructor
    · rintro ⟨old,added⟩ ⟨q,t⟩ hq
      change q.val < i+1 at hq
      by_cases eq : q.val = i
      · obtain rfl : q = p := Fin.ext eq
        exact added t
      exact prior.mp old (q,t) (by change q.val < i; omega)
    · intro all
      exact ⟨prior.mpr (fun e he => all e (Nat.lt_succ_of_lt he)),
        fun t => all (p,t) (Nat.lt_succ_self i)⟩
  obtain ⟨⟨same,hit⟩,price⟩ :=
    loop_bound (body := fun i z => run visit (i,z)) ok zero next
  have span : (∀ e : Fin m × Bool, e.1.val < m → c (G.edge e).1 = c (G.edge e).2) ↔ Spans G J := by
    rw [spans_iff s.colors]
    exact ⟨fun all e => all e e.1.isLt,fun all e _ => all e⟩
  simp only [inspectAll,run_input,Transfer.run,flag,ReadView.run,run_loop]
  refine ⟨same,hit.trans span,?_⟩
  rwa [show 44+28*Time.width n = 42+28*Time.width n+2 by omega]

end GMP.SpanCheck
