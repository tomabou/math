import Rank2.OnlineRetry.Log

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineRetry
open Online Online.Ordinal
open Forest Forest.Circuit Forest.Secant Forest.Retry UniformForest
open OnlineAssets OnlinePack OnlineSecant UniformForest.Queue
open UniformDense (Post fill fill_ok)
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {s u v t p r : ℕ} {E : Engine d m (Channel p)} {Z : Code A (Point d)}
    {Y : Memory m p} {D : Depot A m (Channel p) Unit}
    {W : Support m} {L : Layout Y} {o : Ref Y}


open CapList
variable {K : Type} [Field K] [DecidableEq K] {h : K → ℕ} {J₁ : Type}

def Sends (h : K → ℕ) (a : A K) (f : Flow A (fun _ : J₁ => B)) (j : J₁) (b : B K) : Prop :=
  ∃ w, Trace h f a w 0 (.send j b)

namespace Sends
variable {a : A K} {b₀ : B K} {j : J₁} {f g : Flow A (fun _ : J₁ => B)} {D : Wire}

theorem branch {z : Code A Flag} (hz : (z.run h a).peak = 0)
    (e : Sends h a (if (z.run h a).val then f else g) j b₀) :
    Sends h a (Flow.branch z f g) j b₀ := by
  obtain ⟨w,ht⟩ := e
  exact ⟨_,by simpa only [hz,Nat.max_zero] using Trace.branch z ht⟩

theorem after {z : Code D A} {x : D K} (hz : (z.run h x).peak = 0)
    (e : Sends h (z.run h x).val f j b₀) :
    Sends h x (Flow.after z f) j b₀ := by
  obtain ⟨w,ht⟩ := e
  exact ⟨_,by simpa only [hz,Nat.max_zero] using Trace.after z ht⟩

theorem bind {g : J₁ → Flow B (fun _ : I => D)} {i : I} {x : D K}
    (e : Sends h a f j b₀) (t : Sends h b₀ (g j) i x) :
    Sends h a (f.bind g) i x := by
  obtain ⟨w,ht⟩ := e
  obtain ⟨v,hv⟩ := t
  exact ⟨_,ht.bind hv⟩

theorem label : Sends h a (Flow.label j) j a := ⟨_,Trace.label h a j⟩
theorem first {k : ℕ} : Sends h (A:=Both A Index) (a,k) (Flow.send j .fst) j a :=
  ⟨_,Trace.send h (A:=Both A Index) (V:=fun _ : J₁ => A) (a,k) j .fst⟩
end Sends

theorem walkTrace (h : K → ℕ) (x : A K) (e : I → Bool) (l : List I) (k : ℕ) :
    Sends h (A:=Both A Index) (x,k) (walk e l)
      ((l.filter e).take k,decide (k ≤ (l.filter e).length)) x := by
  induction l generalizing k with
  | nil =>
    rw [walk]
    apply Sends.branch rfl
    change Sends h _ (if decide (k ≤ 0) then _ else _) _ _
    cases k with
    | zero => exact .first
    | succ k => exact .first
  | cons i l ih =>
    rw [walk]
    apply Sends.branch rfl
    change Sends h _ (if decide (k ≤ 0) then _ else _) _ _
    cases k with
    | zero => simp;exact .first
    | succ k =>
      rw [ite_eq_right (by simp : ¬decide (k+1 ≤ 0) = true)]
      apply Sends.branch rfl
      change Sends h _ (if e i then _ else _) _ _
      split
      · next he =>
        apply Sends.after rfl
        refine (ih k).bind ?_
        simp only [he, List.filter_cons_of_pos,List.take_succ_cons,List.length_cons,
          Nat.succ_le_succ_iff]
        exact .label
      · next he => simpa [he] using ih (k+1)


variable [Fintype I] [Address I]

noncomputable def batch (f : Retry.Report m I) (s : ℕ) : Bunch f :=
  ⟨SortedCap.chosen (marks f) s,SortedCap.chosen_sub _ _⟩

theorem issued (h : K → ℕ) (x : A K) (e : I → Bool) (s : ℕ) :
    Sends h x (SortedCap.run e s)
      (SortedCap.chosen e s,decide (s ≤ (flagged e).card)) x := by
  have ha : Sends h x (CapList.scan e (ordered Finset.univ) s)
      (SortedCap.picked e s,decide (s ≤ (flagged e).card)) x := by
    unfold CapList.scan Flow.keep
    apply Sends.after rfl
    rw [SortedCap.flagged_size]
    exact walkTrace h x e _ _
  exact ha.bind .label

theorem taken (h : K → ℕ) (x : A K) (f : Retry.Report m I) (s : ℕ) :
    Sends h x (takeMany f s)
      (if decide (s ≤ (varied f).card) then some (batch f s) else none) x := by
  refine (issued h x (marks f) s).bind ?_
  dsimp only
  have ht : flagged (marks f) = varied f := rfl
  rw [ht]
  split
  · rw [dite_eq_left (show SortedCap.chosen (marks f) s ⊆ varied f from SortedCap.chosen_sub _ _)]
    exact .label
  exact .label

end Rank2.OnlineRetry

