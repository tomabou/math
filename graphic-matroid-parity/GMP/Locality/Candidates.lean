import GMP.Locality.Active

/-!
# Repeated proposals cannot reuse free information

Every executed trial receives the original graph without the
temporary tables of earlier attempts. Charge each trial for the
four endpoint positions of each label in its proposed mask,
including a proposal subsequently discarded. The sum of these
charges fits in the observed prefix of loads.
-/

namespace GMP.Execution.Locality.Trials

variable {n m : ℕ}

def Honest (q : Check) (n m : ℕ) : Prop :=
  shape q ∧ ∀ H : Instance (Fin n) (Fin m),
    (q.eval (GMP.encode H)).1.1.1 = GMP.encode H ∧
    H.Feasible (GMP.decode m (q.eval (GMP.encode H)).1.1.2)

theorem isolated (q : Check) (x : GMP.Input) :
    history [q] x = ([proposed (q.eval x).1],(q.eval x).2 ++ [.assign,.guard]) := by
  rw [history]
  unfold record
  generalize q.eval x = r
  rcases r with ⟨⟨y,b⟩,events⟩
  cases b <;> rfl

theorem charge {q : Check} (safe : Honest q n m) (G : Instance (Fin n) (Fin m)) :
    4*(GMP.decode m (q.eval (GMP.encode G)).1.1.2).card ≤
      (q.eval (GMP.encode G)).2.count .load := by
  have singleton : ∀ p ∈ [q], shape p := by
    intro p h
    obtain rfl := List.mem_singleton.mp h
    exact safe.1
  obtain ⟨s,small,_,ok⟩ := supported singleton n (GMP.encode G).2
  rw [isolated] at small
  simp only [List.count_append,List.count_cons,List.count_nil] at small
  have paid : s.card ≤ (q.eval (GMP.encode G)).2.count .load := small
  refine le_trans (Keeps.card (keeps_of_output G _ s ?_)) paid
  intro H same
  have len := (Endpoints.encode_valid G).1.trans (Endpoints.encode_valid H).1.symm
  have both := ok _ len same
  rw [isolated,isolated] at both
  have mask : (q.eval (GMP.encode G)).1.1.2 = (q.eval (GMP.encode H)).1.1.2 :=
    congrArg Prod.fst (List.cons.inj (congrArg Prod.fst both)).1
  rw [mask]
  exact (safe.2 H).2

def proposedSize (m : ℕ) (x : Data) : ℕ := (GMP.decode m x.1).card

theorem every {fs : List Check} (valid : ∀ q ∈ fs, Honest q n m)
    (G : Instance (Fin n) (Fin m)) :
    4 * ((history fs (GMP.encode G)).1.map (proposedSize m)).sum ≤
      (history fs (GMP.encode G)).2.count .load := by
  induction fs with
  | nil => exact le_rfl
  | cons q fs ih =>
    have head := valid q (.head _)
    have one := charge head G
    have same := (head.2 G).1
    have tail := ih (fun f hf => valid f (.tail _ hf))
    by_cases hit : (q.eval (GMP.encode G)).1.2 = true
    · simpa [history,record,hit,pureVal,proposedSize,proposed] using one
    simp [history,record,hit,same,proposedSize,proposed,Nat.mul_add]
    exact Nat.add_le_add one tail

private theorem enumeration (G : Instance (Fin n) (Fin m)) (L : ℕ) :
    (Code.eval (Enumerate.front L) (GMP.encode G)).1.1.1 = GMP.encode G ∧
      G.Feasible (GMP.decode m (Code.eval (Enumerate.front L) (GMP.encode G)).1.1.2) := by
  by_cases small : m ≤ L
  · obtain ⟨J,good,eq,_⟩ := Enumerate.front_spec L G
    rw [eq,GMP.decode_mask]
    exact ⟨rfl,(good (decide_eq_true small)).1⟩
  have zero : Array.replicate m false = GMP.mask (∅ : Finset (Fin m)) := (Greedy.initial G).1
  have res := Enumerate.front_run G L
  rw [ite_eq_right small] at res
  change (Screen.run (Enumerate.front L) (GMP.encode G)).1.1.1 = GMP.encode G ∧
    G.Feasible (GMP.decode m (Screen.run (Enumerate.front L) (GMP.encode G)).1.1.2)
  simp only [res,zero,GMP.decode_mask]
  exact ⟨trivial,G.feasible_empty⟩

theorem honest (L : ℕ) : ∀ q ∈ Shortcut.tests L, Honest q n m := by
  intro q h
  refine ⟨legal L _ h,?_⟩
  intro G
  simp only [Shortcut.tests,Shortcut.stages,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · obtain ⟨J,good,eq,_⟩ := Screen.front_spec G
    rw [eq,GMP.decode_mask]
    exact ⟨rfl,good⟩
  · obtain ⟨J,good,⟨_,_,_,eq⟩,_⟩ := SpanCheck.front_spec false G
    rw [eq,GMP.decode_mask]
    exact ⟨rfl,good⟩
  · obtain ⟨J,good,⟨_,_,_,eq⟩,_⟩ := SpanCheck.front_spec true G
    rw [eq,GMP.decode_mask]
    exact ⟨rfl,good⟩
  exact enumeration G L

theorem candidates (L : ℕ) (G : Instance (Fin n) (Fin m)) :
    4 * ((history (Shortcut.tests L) (GMP.encode G)).1.map (proposedSize m)).sum ≤
      (Shortcut.probe (Shortcut.tests L) (GMP.encode G)).2.count .load := by
  rw [← trace]
  exact every (honest L) G

end GMP.Execution.Locality.Trials
