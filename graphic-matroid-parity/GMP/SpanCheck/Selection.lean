import GMP.SpanCheck.Inspection
import GMP.Screen.Scan

/-!
# Keeping the disjoint set forest after either greedy scan

The Boolean parameter selects the order when constructing the code.
No instruction reverses the array or rearranges its labels.
-/

namespace GMP.SpanCheck

open GMP.Execution GMP.Reduction.ArrayCode GMP.Screen

def ascending : P Screen.Context Forest :=
  .pipe (start (.fst (.fst .arg)) (.snd .arg)) <|
    .loop (.snd (.fst .arg)) (offer (.snd (.fst .arg)))

def select (up : Bool) : P GMP.Input Forest :=
  .bind pairs (if up then ascending else sweep)

theorem ascending_run (x : GMP.Input) (m : ℕ) :
    run ascending (x,m) = keep (x,m) (Greedy.scan x m) := by
  have loop (w : Greedy.Working) :
      Cost.loop m (fun i z => run (offer (.snd (.fst .arg))) (i,z)) ((x,m),w) =
        keep (x,m) (Cost.loop m (Greedy.offer x.2) w) := by
    simp only [offer_run,ReadView.run]
    exact carry_loop (fun i (z : Screen.Context) => Greedy.offer z.1.2 i) m (x,m) w
  simp only [ascending,run_pipe,start_run,ReadView.run,run_loop,Cost.bind,keep,loop,Greedy.scan]
  exact Prod.ext rfl (by dsimp only; omega)

theorem descending_scan (x : GMP.Input) :
    (run Screen.scan x).1 =
      ((run (select false) x).1.1.1,(run (select false) x).1.2.2) := by
  simp only [Screen.scan,select,run_bind,run_output,Transfer.run,Cost.bind,
    Bool.false_eq_true,ite_false]

variable {n m : ℕ} (G : Instance (Fin n) (Fin m))

private theorem descending_spec :
    let z := run (select false) (GMP.encode G)
    z.1.1 = (GMP.encode G,m) ∧ (∃ J, Greedy.Snapshot G J z.1.2) ∧
      z.2 ≤ 15+10*n+98*m+28*m*Time.width n := by
  let init : Screen.State := ((GMP.encode G,m),(Greedy.start n).1,Array.replicate m false)
  have zero : Screen.Good G 0 init := by
    refine ⟨rfl,∅,Greedy.initial G,?_⟩
    simp
  obtain ⟨⟨same,J,snap,_⟩,price⟩ :=
    loop_bound (body := fun i z => run Screen.step (i,z)) (Screen.Good G) zero (advance G)
  have hn : (GMP.encode G).1 = n := rfl
  have size : numPairs (GMP.encode G).2 = (m,3) := numPairs_encode G
  have initial := (Greedy.start_spec n).2
  simp only [select,Bool.false_eq_true,ite_false,run_bind,pairs_run,size,sweep,run_pipe,
    start_run,Cost.bind,keep,ReadView.run,Cost.alloc,hn,run_loop]
  refine ⟨same,⟨J,snap⟩,?_⟩
  change 3 + (((Greedy.start n).2 + (1+3*m) + 1) +
    (Cost.loop m (fun i z => run step (i,z)) init).2 + 1) + 1 ≤ _
  rw [show 15+10*n+98*m+28*m*Time.width n =
      15+10*n+3*m+m*(93+28*Time.width n+2) by ring]
  omega

theorem select_spec (up : Bool) :
    let z := run (select up) (GMP.encode G)
    z.1.1 = (GMP.encode G,m) ∧ (∃ J, Greedy.Snapshot G J z.1.2) ∧
      z.2 ≤ 15+10*n+98*m+28*m*Time.width n := by
  cases up
  · exact descending_spec G
  obtain ⟨ok,cost⟩ := Greedy.scan_spec G
  have size : numPairs (GMP.encode G).2 = (m,3) := numPairs_encode G
  simp only [select,ite_true,run_bind,pairs_run,size,Cost.bind,ascending_run,keep]
  exact ⟨trivial,⟨_,ok⟩,by omega⟩

end GMP.SpanCheck
