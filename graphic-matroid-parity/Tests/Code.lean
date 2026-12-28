import GMP.Execution.Scalar
import Mathlib.Algebra.Field.ZMod

/-!
# A program with a data-dependent trace

The first field of each row is a label. If the flag is set, add the
last field to the result. Every row costs three loads, including the
rows on which the addition is skipped. The extra cost of the addition
is visible in the returned log.
-/

namespace GMP.Execution.CodeExample

open ScalarTrace

abbrev K := ZMod 2
abbrev Row := ℕ × Bool × ℕ
abbrev State := (Array Row × ℕ) × ℕ

def layout : Format K false Row := .pair .index (.pair .bit .index)

def next : ScalarTerm K (ℕ × State) ℕ :=
  .bind (.read layout (.fst (.fst (.snd .arg))) (.fst .arg) (.lit layout (0,false,0)))
    (.branch (.value .bit (.fst (.snd (.snd .arg))))
      (.idx .add (.snd (.snd (.fst .arg))) (.snd (.snd (.snd .arg))))
      (.value .index (.snd (.snd (.fst .arg)))))

def step : Code K (ℕ × State) State :=
  .bind next (.value (.split (.comp .snd .fst) .arg))

def sum : Code K (Array Row) ℕ :=
  .bind (.size .arg)
    (.input (.save .index (.lit .index 0))
      (.output (.loop (.snd (.fst .arg)) step) .snd))

#guard sum.eval #[] == (0,[.load,.assign,.guard])
#guard sum.eval #[(1,false,41)] ==
  (0,[.load,.assign,.guard,.load,.load,.load,.assign,.guard,.assign,.arithmetic,.guard])
#guard sum.eval #[(1,true,41)] ==
  (41,[.load,.assign,.guard,.load,.load,.load,.assign,.guard,.arithmetic,
    .assign,.arithmetic,.guard])
#guard erase (sum.eval #[(2,true,5),(0,false,9),(8,true,16)]) == (21,29)
#guard sum.base.measured #[(2,true,5),(0,false,9),(8,true,16)] == (21,23)

def quotient : Code K (K × K) K :=
  .observe (.field .div (.fst .arg) (.snd .arg))

#guard quotient.eval (1,1) == (1,[.field])

def early : Code K ℕ ℕ :=
  .untilFlag .arg (.value (.comp .snd (.save .bit (.lit .bit true))))

#guard early.eval 0 == (0,[.guard])
#guard early.eval 500 == (500,[.guard,.guard])


/-- One iteration sees the three fields before the conditional addition. -/
theorem step_spec (xs : Array Row) (i a : ℕ) (h : i < xs.size) :
    let z := step.eval (i,(xs,xs.size),a)
    let r := xs[i]
    z.1 = ((xs,xs.size), if r.2.1 then a + r.2.2 else a) ∧
    z.2.length = 6 + (if r.2.1 then 1 else 0) := by
  simp only [step,next,Code.eval,ScalarTerm.eval,Transfer.run,ReadView.run,
    Format.access_eq,Array.getElem?_eq_getElem h,Option.getD_some,join,choose,pureVal]
  cases xs[i].2.1 <;> exact ⟨rfl,rfl⟩

private theorem scan (xs : Array Row) (n i a : ℕ) (h : i+n = xs.size) :
    let z := repeatFrom step.eval n i ((xs,xs.size),a)
    let yes := (xs.toList.drop i).filter (fun r => r.2.1)
    z.1.2 = a + (yes.map (fun r => r.2.2)).sum ∧
    z.2.length = 1 + 8*n + yes.length := by
  induction n generalizing i a with
  | zero =>
    have e : xs.toList.length ≤ i := by simpa using h.ge
    simp [repeatFrom,List.drop_eq_nil_of_le e]
  | succ n ih =>
    have hi : i < xs.size := by omega
    have eq : xs.toList.drop i = xs[i] :: xs.toList.drop (i+1) := by
      exact List.drop_eq_getElem_cons (l := xs.toList) (i := i) (by simpa using hi)
    obtain ⟨st,events⟩ := step_spec xs i a hi
    simp only [repeatFrom,st,events,List.length_cons,List.length_append,eq]
    have law := ih (i+1) (if xs[i].2.1 then a+xs[i].2.2 else a) (by omega)
    cases he : xs[i].2.1 <;>
      simp only [List.filter_cons,he,ite_true,Bool.false_eq_true,ite_false,
        List.length_cons,List.map_cons,List.sum_cons] at law ⊢ <;>
      constructor <;> omega

/-- The sum of all enabled weights and the exact number of primitive
events on any array, including the empty array. -/
theorem sum_spec (xs : Array Row) :
    let yes := xs.toList.filter (fun r => r.2.1)
    erase (sum.eval xs) =
      ((yes.map (fun r => r.2.2)).sum,3 + 8*xs.size + yes.length) := by
  have law := scan xs xs.size 0 0 (by omega)
  simp only [List.drop_zero,Nat.zero_add] at law
  change ((repeatFrom step.eval xs.size 0 ((xs,xs.size),0)).1.2,
    (repeatFrom step.eval xs.size 0 ((xs,xs.size),0)).2.length+1+1) = _
  rw [law.1,law.2]
  congr 1
  omega

#print axioms Code.eval
#print axioms Code.realize
#print axioms Code.scalar_spec

end GMP.Execution.CodeExample
