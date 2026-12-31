import Rank2.Forest.Branch

/-! A successful finite search permits the continuation to specialize
its static addresses to the selected label, with all failed tests paid. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Branch
open Code Run

variable {I : Type} {A B : Wire} {K : Type} [Field K] [DecidableEq K]
    {w v h b : ℕ} {x : A K} {g : Gauge K} {R : B K → Prop}
    {t : I → Code A Flag} {k : I → Code A B} {l : List I} {f : I → Bool}

def pick (t : I → Code A Flag) (l : List I) (k : I → Code A B) (fallback : Code A B) :=
  first t (fun a => a.elim fallback k) l

theorem pick_runs (fallback : Code A B)
    (ht : ∀ i ∈ l, Meets ((t i).run (height g) x) (f i) w h)
    (hy : ∃ i ∈ l, f i = true)
    (hk : ∀ i ∈ l, f i = true → Runs g (k i) x R v b) :
    Runs g (pick t l k fallback) x R (l.length*(w+1)+v) (max h b) := by
  unfold pick
  induction l with
  | nil => simp at hy
  | cons i l ih =>
    rw [first,List.length_cons,Nat.succ_mul]
    have hc : Runs g (if f i then k i else first t (fun a => a.elim fallback k) l)
        x R (l.length*(w+1)+v) (max h b) := by
      cases he : f i
      · refine ih (fun j hj => ht j (List.mem_cons_of_mem _ hj)) ?_
          (fun j hj => hk j (List.mem_cons_of_mem _ hj))
        obtain ⟨j,hj,hf⟩ := hy
        rcases List.mem_cons.mp hj with rfl|hl
        · rw [he] at hf; contradiction
        · exact ⟨j,hl,hf⟩
      · exact (hk _ (by simp) he).weaken (Nat.le_add_left ..) (le_max_right ..)
    exact (Runs.cond (f := fun z =>
      if z then k i else first t (fun a => a.elim fallback k) l)
      (ht _ (by simp)) hc).weaken (by omega) (by omega)

theorem pick_prop (P : I → Prop) [DecidablePred P] (fallback : Code A B)
    (ht : ∀ i ∈ l, Meets ((t i).run (height g) x) (decide (P i)) w h)
    (hy : ∃ i ∈ l, P i)
    (hk : ∀ i ∈ l, P i → Runs g (k i) x R v b) :
    Runs g (pick t l k fallback) x R (l.length*(w+1)+v) (max h b) :=
  pick_runs fallback ht (by simpa using hy) (fun i hi he => hk i hi (of_decide_eq_true he))

end Rank2.Forest.Branch
