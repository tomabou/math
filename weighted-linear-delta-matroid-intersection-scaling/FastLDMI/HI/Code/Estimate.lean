import FastLDMI.HI.Code.Run

/-!
# Elementary bounds for the counted loops
-/
namespace FastLDMI.HI.Code
open LDMI Finset Sum
variable {A B U : Type} {n m : ℕ} {l : List U} {s t : U → ℕ}

theorem visit_mono (h : ∀ x ∈ l, s x ≤ t x) : visit l s ≤ visit l t := by
  unfold visit
  apply Nat.add_le_add_left
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (Nat.add_le_add_right (h _ List.mem_cons_self) _)
      (ih fun _ m => h _ (List.mem_cons_of_mem _ m))

theorem visit_const (l : List U) (n : ℕ) : visit l (fun _ => n) = 4 + l.length * (n+4) := by
  simp [visit]

theorem visit_le (h : ∀ x ∈ l, t x ≤ n) : visit l t ≤ 4 + l.length * (n+4) := by
  rw [← visit_const]
  exact visit_mono h

theorem visit_axis [Fintype U] (a : Axis U) (t : U → ℕ) :
    visit a.indices t = 4 + ∑ i, (t i + 4) := by
  classical
  unfold visit
  rw [← List.sum_toFinset _ a.nodup,a.complete]

theorem visit_two [Fintype U] [DecidableEq U] (a : Axis U) (mask : Finset U)
    (h : ∀ x, t x ≤ n + if x ∈ mask then m else 0) :
    visit a.indices t ≤ 4 + Fintype.card U * (n+4) + mask.card * m := by
  rw [visit_axis,add_assoc]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ x, ((n+4) + if x ∈ mask then m else 0) :=
      sum_le_sum fun x _ => by have := h x; omega
    _ = _ := by
      rw [sum_add_distrib,← sum_filter]
      simp

theorem seek_le {f : U → Option A} (h : ∀ x ∈ l, t x ≤ n) :
    searchTime f t l ≤ 1 + l.length * (n+5) := by
  induction l with
  | nil => simp [searchTime]
  | cons a l ih =>
    have ht := h _ List.mem_cons_self
    have := ih (fun _ m => h _ (List.mem_cons_of_mem _ m))
    rw [searchTime,List.length_cons,Nat.add_mul,one_mul]
    split <;> omega

theorem fold_le {f : U → B → B} {t : U → B → ℕ} {a : B}
    (h : ∀ x ∈ l, ∀ y, t x y ≤ n) :
    foldTime f t a l ≤ 1 + l.length * (n+5) := by
  induction l with
  | nil => simp [foldTime]
  | cons x l ih =>
    have ht := h _ List.mem_cons_self (l.foldr f a)
    have := ih (fun _ m => h _ (List.mem_cons_of_mem _ m))
    simp only [foldTime,List.length_cons,Nat.add_mul,one_mul]
    omega

theorem repeat_le {f : A → A ⊕ B} {t : A → ℕ} (h : ∀ x, t x ≤ n) (k : ℕ) (a : A) :
    repeatTime f t k a ≤ 2 + k * (n+4) := by
  induction k generalizing a with
  | zero => simp [repeatTime]
  | succ k ih =>
    rw [repeatTime,Nat.add_mul,one_mul]
    have := h a
    split
    · rename_i y _
      have := ih y; omega
    omega

theorem scatter_le {slot : U → ℕ} {put : U → B → B} {u : U → B → ℕ} {a : B}
    (h : ∀ x, t x ≤ n) (g : ∀ x y, u x y ≤ m) :
    scatterTime slot t put u a l ≤
      (4 + l.length * (n+6)) + (4 + (Bins.peak slot l+1)*5) + (1 + l.length*(n+m+8)) := by
  unfold scatterTime
  apply Nat.add_le_add
  · apply Nat.add_le_add
    · exact visit_le (n := n+2) (fun i _ => Nat.add_le_add_right (h i) _)
    · rw [visit_const,List.length_range]
  apply fold_le (n := n+m+3)
  exact fun x _ y => Nat.add_le_add_right (Nat.add_le_add (h x) (g x _)) _

theorem refresh_le [Fintype U] [DecidableEq U] {t : U → U → ℕ} {s : Finset U} (a : Axis U)
    (h : ∀ i j, t i j ≤ n) :
    refreshTime a.indices s t ≤
      3 + (4 + Fintype.card U * 16 + s.card * (2 * (4 + Fintype.card U * (n+4)))) := by
  unfold refreshTime
  apply Nat.add_le_add_left
  apply visit_two (n := 12)
  intro i
  apply Nat.add_le_add_left
  split
  · rw [two_mul,← a.length_eq]
    exact Nat.add_le_add (visit_le fun _ _ => h _ _) (visit_le fun _ _ => h _ _)
  exact le_rfl

end FastLDMI.HI.Code
