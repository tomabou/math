import GMP.Screen.Dispatch

/-!
# Every greedy offer succeeds on a forest

After i trials the mask covers exactly the last i labels. The
screen therefore returns the full mask before any further test.
-/

namespace GMP.Execution.Locality

open Finset Screen
open GMP.Reduction.ArrayCode (numPairs numPairs_encode keep loop_bound)

variable {n m : ℕ}

private def suffix (m i : ℕ) := (univ : Finset (Fin m)).filter (fun j => m-i ≤ j.val)

theorem forest_scan (G : Instance (Fin n) (Fin m)) (forest : G.Feasible univ) :
    (Screen.run scan (GMP.encode G)).1 = (GMP.encode G,GMP.mask (univ : Finset (Fin m))) := by
  let init : Screen.State :=
    ((GMP.encode G,m),(Greedy.start n).1,Array.replicate m false)
  let good := fun i (w : Screen.State) =>
    w.1 = (GMP.encode G,m) ∧ Greedy.Snapshot G (suffix m i) w.2
  have zero : good 0 init := by
    have empty : suffix m 0 = ∅ := by ext j; simp [suffix]
    exact ⟨rfl,by rw [empty]; exact Greedy.initial G⟩
  have advance (i : ℕ) (hi : i < m) (w : Screen.State) (h : good i w) :
      good (i+1) (Screen.run step (i,w)).1 ∧
      (Screen.run step (i,w)).2 ≤ 93+28*Time.width n := by
    let p : Fin m := ⟨m-(i+1),by omega⟩
    have fresh : p ∉ suffix m i := by simp [suffix,p]; omega
    have yes := G.feasible_subset forest (subset_univ (insert p (suffix m i)))
    have test := (Driver.Serial.test_iff _ _).mpr ((G.feasible_iff_independent _).mp yes)
    have next : Greedy.next G (suffix m i) p = suffix m (i+1) := by
      rw [Greedy.next,ite_eq_left test]
      ext j
      simp only [suffix,mem_insert,mem_filter,mem_univ,true_and,Fin.ext_iff]
      dsimp only [p]
      omega
    obtain ⟨after,price⟩ := h.2.offer fresh
    rw [next] at after
    simp only [step_run,h.1]
    refine ⟨⟨rfl,after⟩,?_⟩
    dsimp only [p] at price
    omega
  obtain ⟨⟨same,bits,_⟩,_⟩ :=
    loop_bound (body := fun i z => Screen.run step (i,z)) good zero advance
  have all : suffix m m = univ := by ext j; simp [suffix]
  rw [all] at bits
  have hn : (GMP.encode G).1 = n := rfl
  have size : numPairs (GMP.encode G).2 = (m,3) := numPairs_encode G
  simp only [scan,run_bind,pairs_run,size,run_output,Transfer.run,sweep,run_pipe,
    start_run,Cost.bind,keep,ReadView.run,Cost.alloc,hn,run_loop]
  dsimp only [init] at same bits
  rw [same,bits]

private theorem composed {X Y Z : Type} (p : P X Y) (q : P Y Z) (x : X) (y : Y) (z : Z)
    (a : (Screen.run p x).1 = y) (b : (Screen.run q y).1 = z) :
    ((Code.pipe p q).eval x).1 = z := by
  change (Screen.run (.pipe p q) x).1 = _
  simp only [run_pipe,Cost.bind,a,b]

theorem forest_front (G : Instance (Fin n) (Fin m)) (forest : G.Feasible univ) :
    (front.eval (GMP.encode G)).1 =
      ((GMP.encode G,GMP.mask (univ : Finset (Fin m))),true) := by
  have checked := (check_run (GMP.encode G) (univ : Finset (Fin m))).1
  have yes : full (GMP.encode G).1 m (univ : Finset (Fin m)).card = true := by simp [full]
  rw [yes] at checked
  exact composed scan check _ _ _ (forest_scan G forest) checked

end GMP.Execution.Locality
