import GMP.Enumerate.Scan
import GMP.Screen.Bound

/-!
# Keeping the best mask

Only the current best mask and the current trial are live. Their owners
are disjoint. A strict improvement takes the new mask, so ties retain the
earliest winner. A rejected label cannot invalidate the trial. Every
feasible subset has a trial that returns the whole subset.
-/

namespace GMP.Enumerate

open GMP.Execution GMP.Reduction.ArrayCode GMP.Screen

abbrev Saved := Array Bool × ℕ
abbrev Holding := Saved × TaskInput

private def prepare : M (TaskInput × Array Bool) Counter :=
  .comp carryRight (.save .index (number 0))

private def result : M Counter Holding :=
  .comp .assoc <| .comp (.split .swap .arg) <| .comp .assoc <|
  .comp (.split .arg (.comp .unassoc .swap)) .unassoc

def score : P (ℕ × TaskInput) Holding :=
  .pipe restricted (.input prepare (.output count result))

def improve : P (Saved × Holding) Holding :=
  .branch (.idx .lt (.snd (.fst .arg)) (.snd (.fst (.snd .arg))))
    (.value .snd) (.value (.split .arg .snd))

def revisit : P (ℕ × Holding) Holding :=
  .input carryLeft (.pipe (.frame score) improve)

def contestStep : P (ℕ × ℕ × Holding) (ℕ × Holding) :=
  .input carryLeft (.frame revisit)

def winner : P (ℕ × Holding) Holding :=
  .output (.loop (.fst .arg) contestStep) .snd

theorem improve_run (old : Saved) (new : Holding) :
    run improve (old,new) = (if old.2 < new.1.2 then new else (old,new.2),2) := by
  have test : val (.idx .lt (.snd (.fst .arg)) (.snd (.fst (.snd .arg))))
      (old,new) = (decide (old.2 < new.1.2),1) := rfl
  simp only [improve,run_branch,test,Cost.branch,decide_eq_true_eq,run_value,
    Cost.ret,Transfer.run]
  split <;> rfl

theorem revisit_run (i : ℕ) (s : Holding) :
    let z := run score (i,s.2)
    run revisit (i,s) =
      (if s.1.2 < z.1.1.2 then z.1 else (s.1,z.1.2),z.2+3) := by
  simp only [revisit,run_input,carryLeft,Transfer.run,run_pipe,Cost.bind,run_frame,
    improve_run]

theorem contestStep_run (i : ℕ) (z : ℕ × Holding) :
    run contestStep (i,z) =
      ((z.1,(run revisit (i,z.2)).1),(run revisit (i,z.2)).2) := by
  simp only [contestStep,run_input,carryLeft,Transfer.run,run_frame]

variable {n m : ℕ} (G : Instance (Fin n) (Fin m))

theorem score_spec (j : ℕ) :
    ∃ J : Finset (Fin m), G.Feasible J ∧ (G.Feasible (candidate m j) → J = candidate m j) ∧
      (run score (j,GMP.encode G,m)).1 = ((GMP.mask J,J.card),GMP.encode G,m) ∧
      (run score (j,GMP.encode G,m)).2 ≤ 12+10*n+107*m+28*m*Time.width n := by
  obtain ⟨J,ok,all,mask,cost⟩ := restricted_spec G j
  obtain ⟨cnt,fee⟩ := counted (GMP.encode G) J
  refine ⟨J,ok,all,?_⟩
  simp only [score,run_pipe,Cost.bind,mask,run_input,run_output,prepare,carryRight,result,
    Transfer.run,ReadView.run,number,cnt]
  exact ⟨trivial,by omega⟩

private def Leads (i : ℕ) (z : Holding) : Prop :=
  ∃ J : Finset (Fin m), G.Feasible J ∧ z = ((GMP.mask J,J.card),GMP.encode G,m) ∧
    ∀ k < i, G.Feasible (candidate m k) → (candidate m k).card ≤ J.card

private theorem better (i : ℕ) (s : Holding) (hs : Leads G i s) :
    Leads G (i+1) (run revisit (i,s)).1 ∧
      (run revisit (i,s)).2 ≤ 2 * Screen.overhead n m := by
  obtain ⟨J,good,rfl,earlier⟩ := hs
  obtain ⟨U,ok,all,out,cost⟩ := score_spec G i
  have dominates (q : ℕ) (old : J.card ≤ q) (new : U.card ≤ q) :
      ∀ k < i+1, G.Feasible (candidate m k) → (candidate m k).card ≤ q := by
    intro k hk feasible
    by_cases here : k = i
    · subst k
      rw [← all feasible]
      exact new
    exact (earlier k (by omega) feasible).trans old
  simp only [revisit_run,out]
  refine ⟨?_,by unfold Screen.overhead; omega⟩
  split
  · exact ⟨U,ok,rfl,dominates _ (by omega) le_rfl⟩
  exact ⟨J,good,rfl,dominates _ le_rfl (by omega)⟩

/-- The outer loop carries its bound alongside the unique incumbent.
The frame changes only the latter, at the exact cost of the trial. -/
private theorem competition (trial : ℕ → Holding → Cost.Run Holding)
    (step : ℕ → ℕ × Holding → Cost.Run (ℕ × Holding))
    (frame : ∀ i x, step i x = ((x.1,(trial i x.2).1),(trial i x.2).2))
    (next : ∀ i x, Leads G i x → Leads G (i+1) (trial i x).1 ∧
      (trial i x).2 ≤ 2*Screen.overhead n m)
    (z : ℕ × Holding) (start : Leads G 0 z.2) :
    Leads G (2^m) (Cost.loop (2^m) step z).1.2 ∧
    (Cost.loop (2^m) step z).2 ≤ 1+2^m*(2*Screen.overhead n m+2) := by
  refine loop_bound (init := z) (n := 2^m) (c := 2*Screen.overhead n m)
    (body := step) (fun i x => Leads G i x.2) start ?_
  intro i _ x h
  simp only [frame]
  exact next i x.2 h

theorem winner_spec :
    let z : ℕ × Holding := (2^m,(Array.replicate m false,0),GMP.encode G,m)
    ∃ J : Finset (Fin m), G.Maximum J ∧
      (run winner z).1 = ((GMP.mask J,J.card),GMP.encode G,m) ∧
      (run winner z).2 ≤ 1+2^m*(2*Screen.overhead n m+2) := by
  let z : ℕ × Holding := (2^m,(Array.replicate m false,0),GMP.encode G,m)
  have base : Leads G 0 z.2 := by
    have zero : Array.replicate m false = GMP.mask (∅ : Finset (Fin m)) :=
      (Greedy.initial G).1
    exact ⟨∅,G.feasible_empty,by simp [z,zero],by simp⟩
  obtain ⟨⟨J,ok,last,dominates⟩,cost⟩ := competition G
    (fun i s => run revisit (i,s)) (fun i x => run contestStep (i,x))
    contestStep_run (better G) z base
  refine ⟨J,⟨ok,?_⟩,?_⟩
  · intro S feasible
    obtain ⟨j,hj,rfl⟩ := covers S
    exact dominates j hj feasible
  simp only [winner,run_output,run_loop,Transfer.run,ReadView.run]
  exact ⟨last,cost⟩

end GMP.Enumerate
