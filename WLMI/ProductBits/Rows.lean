import WLMI.PivotBits.Affine
import WLMI.Products.CollapseWays

/-!
# Heights inside the addressed sparse matrix application

The row list is built by filtering actual input coefficients. This bound
uses its length before the time cap, including every prefix of a row that
is aborted. No geometric or work inequality is needed here.
-/
noncomputable section
namespace WLMI.ProductBits
open WLMI.PivotBits WLMI.Height WLMI.Design WLMI.Design.Power
variable {K : Type} [Field K] {P N H a b t : ℕ} {g : Gauge K}
    {S C : K → Prop} {v : Vec K P} {p : Tasks K P} {hp : 0 < P}

def Entries (v : Vec K P) (x : K) := ∃ i, v i = x

def RecipeCells (p : Recipe K N) (x : K) :=
  (∃ i j k, p.2.1 i j k = x) ∨ (∃ j k, p.2.2.1 j k = x) ∨ (∃ j k, p.2.2.2 j k = x)

def RecipeHeight (g : Gauge K) (p : Recipe K N) (a : ℕ) := Joint g (RecipeCells p) a

def RowOK (C : K → Prop) (N : ℕ) (l : Row K) :=
  l.length ≤ N ∧ ∀ j ∈ l, C j.2

def TaskOK (C : K → Prop) (N : ℕ) (p : Tasks K P) :=
  ∀ q, RowOK C N (p q).1

omit [Field K] in
theorem row_empty : RowOK C N [] := ⟨by simp,by simp⟩

theorem make_ok [DecidableEq K] {R : Fin N → K} (hc : ∀ j, C (R j)) (H : ℕ) :
    RowOK C N (make H R) := by
  have h (xs : List (Fin N)) : RowOK C xs.length
      (xs.foldr (fun j l => if H ≤ j.val then l else
        if R j = 0 then l else (j.val,R j)::l) []) := by
    induction xs with
    | nil => exact row_empty
    | cons i xs ih =>
      rw [List.length_cons,List.foldr_cons]
      obtain ⟨h₁,h₂⟩ := ih
      split_ifs
      · exact ⟨Nat.le_succ_of_le h₁,h₂⟩
      · exact ⟨Nat.le_succ_of_le h₁,h₂⟩
      refine ⟨Nat.succ_le_succ h₁,?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl|hm
      · exact hc _
      · exact h₂ _ hm
  simpa only [make,List.length_finRange] using h (List.finRange N)

theorem dispatch_ok [DecidableEq K] (hn : 0 < N) (P H s T : ℕ) {A : Tab K N N}
    (ha : ∀ i j, C (A i j)) :
    TaskOK C N (dispatch hn P H s T (rows H A)) := by
  intro q
  dsimp only [dispatch]
  split
  · exact make_ok (ha _) H
  · exact row_empty

theorem columns_ok [DecidableEq K] (j : ℕ) :
    TaskOK (fun x : K => x=1) P (columns P j (units K P j)) := by
  intro q
  dsimp only [columns]
  split
  · exact make_ok (C:=fun x => x=(1:K)) (R:=fun _ : Fin P => (1:K)) (fun _ => rfl) j
  · exact row_empty

theorem dot_gate {w : ℕ → K} (hw : ∀ i, Gate S C t (w i)) {l : Row K}
    (h : RowOK C N l) : Gate S C (t+(N+1)) (Power.dot w l) := by
  have hh (l : Row K) (hc : ∀ j ∈ l, C j.2) :
      Gate S C (t+1+l.length) (Power.dot w l) := by
    induction l with
    | nil =>
      simp only [Power.dot,List.map_nil,List.sum_nil]
      exact Gate.zero.mono (Nat.zero_le _)
    | cons j l ih =>
      have hp := (hw j.1).mul (hc j (List.mem_cons_self ..))
      have hs := ih (fun i hi => hc i (List.mem_cons_of_mem _ hi))
      change Gate _ _ _ (_ + Power.dot w l)
      exact (hp.mono (Nat.le_add_right _ l.length)).add hs
  exact (hh _ h.2).mono (by have := h.1; omega)

variable [DecidableEq K]

/-- Field values touched while traversing the row lists. This includes the
uncapped result even when the actual traversal returns the input vector. -/
inductive Signal (hp : 0 < P) (v : Vec K P) (p : Tasks K P) : K → Prop
  | input (i) : Signal hp v p (v i)
  | coefficient (q j) (h : j ∈ (p q).1) : Signal hp v p j.2
  | term (q j) (h : j ∈ (p q).1) :
      Signal hp v p (j.2 * access hp v (p q) j.1)
  | prefixSum (q) (s : ℕ) :
      Signal hp v p (((p q).1.take s).foldl
        (fun x j => x + j.2 * access hp v (p q) j.1) 0)
  | raw (q) : Signal hp v p (applyTasks hp v p q)
  | returned (q) : Signal hp v p (doTasks hp v p q)

theorem signal_gate (hv : ∀ i, Gate S C t (v i)) (hc : TaskOK C N p) :
    ∀ x, Signal hp v p x → Gate S C (t+(N+1)) x := by
  have hv' (q i) : Gate S C t (access hp v (p q) i) := hv _
  have ht (q) : Gate S C (t+(N+1)) (applyTasks hp v p q) :=
    dot_gate (hv' q) (hc q)
  intro x hx
  cases hx with
  | input i => exact (hv i).mono (by omega)
  | coefficient q j h => exact (Gate.param ((hc q).2 j h)).mono (by omega)
  | term q j h => exact ((hv' q _).mul ((hc q).2 j h)).mono (by omega)
  | prefixSum q s =>
    rw [fold_dot,zero_add]
    refine dot_gate (hv' q) ⟨?_,?_⟩
    · rw [List.length_take]; exact (min_le_right ..).trans (hc q).1
    · intro j hj; exact (hc q).2 _ (List.mem_of_mem_take hj)
  | raw q => exact ht q
  | returned q =>
    unfold doTasks Model.Meter.stopped
    split
    · exact ht q
    · exact (hv q).mono (by omega)

theorem signal_height (hp : 0 < P) (hv : Joint g (Entries v) b)
    (hc : Joint g C a) (ht : TaskOK C N p) :
    Joint g (Signal hp v p) (b+(N+1)*(a+g.loss+1)) :=
  by
    apply hv.advance hc
    simpa only [zero_add] using
      signal_gate (hp:=hp) (v:=v) (S:=Entries v) (t:=0) (fun i => .read ⟨i,rfl⟩) ht

end WLMI.ProductBits
