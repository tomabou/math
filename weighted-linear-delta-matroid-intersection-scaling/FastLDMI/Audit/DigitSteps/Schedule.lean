import FastLDMI.Audit.DigitSteps.Refine

/-! # The actual invocation sequence and exact divisibility of every half -/

namespace FastLDMI.Scaling.DigitSteps
set_option maxHeartbeats 155000

variable {A B C : Type} {m : Nat}


open Driver
variable {X S : Type} {P : Routines X S m} {l : Log P}
  {x : X} {s : S} {n W : Nat} {c : Fin m → Int}

theorem layout {t : Task A B} {f : B → Bool} {r : Task B B} {g : B → C}
    (a : Script P t) (guard : Code f) (body : Script P r) (last : Code g)
    (h : free last = true) {u : A} {v : C}
    (e : execute (.seq (.seq a (.loop guard body)) (.localOp last)) u v l) :
    ∃ b z i j, execute a u b i ∧ During guard (execute body) b z j ∧
      events l = events i ++ events j := by
  obtain ⟨_,_,_,iter,z,r⟩ := seq_events e
  obtain ⟨b,i,j,init,loop,y⟩ := seq_events iter
  rw [execute] at loop
  refine ⟨b,_,i,j,init,loop,?_⟩
  rw [r,y,local_events z,free_eval last h,List.append_nil]

/-- The complete sequence of calls and halvings in the projected log.
This works for any possible values returned by the digit routines. -/
theorem schedule (hn : 0 < n) (hc : ∀ i, (c i).natAbs ≤ sourceBound n W)
    (run : execute (program P) (x,n,c) s l) :
    ∃ k ≤ horizon n W, events l = .first :: rounds k := by
  obtain ⟨u,_,_,_,boot,loop,e⟩ := layout (startup P) (refiningCode X S m)
    (advanceScript P) (finishCode X S m) rfl run
  have r := (script_iff (startup P) (x,n,c) u _).mpr ⟨_,boot,rfl⟩
  obtain ⟨k,hk,_,h,_⟩ := Shield.booted hn hc r
  refine ⟨k,hk,?_⟩
  rw [e,startup_events boot,loop_events loop h]
  rfl

theorem halves_rounds {k : Nat} {a : Int} (h : Event.half a ∈ rounds k) :
    ∃ j < k, a = power (j+1) := by
  induction k with
  | zero => simp [rounds] at h
  | succ k ih =>
    simp [rounds] at h
    rcases h with rfl|h
    · exact ⟨k,Nat.lt_succ_self _,rfl⟩
    obtain ⟨j,t,g⟩ := ih h
    exact ⟨j,Nat.lt_succ_of_lt t,g⟩

/-- Direct assertion on the primitive event stream, including both
the numerical bound and an evenness witness for the operand. -/
theorem exact_half (hn : 0 < n) (hc : ∀ i, (c i).natAbs ≤ sourceBound n W)
    (run : execute (program P) (x,n,c) s l)
    {a : Int} (uses : Block.unit (.half a) ∈ l) :
    0 < a ∧ a.natAbs ≤ Shield.width n W ∧ a = a/2 + a/2 := by
  obtain ⟨k,hk,h⟩ := schedule hn hc run
  have i : Event.half a ∈ events l := List.mem_filterMap.mpr ⟨_,uses,rfl⟩
  rw [h] at i
  obtain ⟨j,t,rfl⟩ := halves_rounds (k:=k) (a:=a) (by simpa using i)
  exact ⟨power_pos _,Shield.power_width hn (Nat.le_trans t hk),
    by rw [power_half,power_next]⟩

end FastLDMI.Scaling.DigitSteps
