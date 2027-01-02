import NR15.Gather.Load

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Buckets

open NR53 NR15.Run NR15.WP NR15.Gate Finset
variable {F : Type} [Field F] [DecidableEq F] {X Y Z : Type} {I : Type*}
  {S : Finset ℕ} {i j k l n m q w b t u a d r v : ℕ} {g f p h : Mem ℕ}
  {δ τ C : ℝ} {e : Mem Bool} {β : Bool}

abbrev Box := Mem ListId
def none : Box := fun _ => (0,fun _ => 0)
def addTo (L : ListId) (j : ℕ) : ListId := (L.1+1,store L.2 L.1 j)
def push (x : Box) (i j : ℕ) := store x i (addTo (x i) j)
def has (L : ListId) (j : ℕ) := ∃ k < L.1, L.2 k = j

variable {x : Box}
theorem push_here (x : Box) (i j : ℕ) : has (push x i j i) j :=
  ⟨(x i).1,by rw [push,store_same];exact Nat.lt_succ_self _,by simp [push,addTo]⟩

theorem push_keep (z : has (x i) j) (a b : ℕ) : has (push x a b i) j := by
  unfold push
  by_cases k : i = a
  · subst a;rw [store_same]
    obtain ⟨u,v,g⟩ := z
    exact ⟨u,Nat.lt_succ_of_lt v,(store_other _ _ v.ne).trans g⟩
  rw [store_other _ _ k];exact z

def pop (x : Box) (n : ℕ) := ∑ j ∈ range n, (x j).1
theorem pop_push : pop (push x i j) n ≤ pop x n + 1 := by
  unfold pop
  by_cases k : i ∈ range n
  · rw [← add_sum_erase _ _ k,← add_sum_erase (range n) (fun j => (x j).1) k]
    have u : ∑ a ∈ (range n).erase i, (push x i j a).1 =
        ∑ a ∈ (range n).erase i, (x a).1 :=
      sum_congr rfl (fun _ h => by rw [push,store_other _ _ (mem_erase.mp h).1])
    rw [u,push,store_same];dsimp [addTo];omega
  have z : ∑ a ∈ range n, (push x i j a).1 = ∑ a ∈ range n, (x a).1 :=
    sum_congr rfl (fun a h => by rw [push,store_other _ _ (show a ≠ i from fun e => k (e ▸ h))])
  rw [z];omega

def emit (x : Box) (i j : ℕ) : ℕ → Box
  | 0 => x
  | k+1 => push (emit x i j k) (i+k) j

theorem pop_emit : pop (emit x i j k) n ≤ pop x n + k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact pop_push.trans (Nat.add_le_add_right ih 1)

theorem emit_has (q : has (x a) b ∨ b = j ∧ i ≤ a ∧ a < i+k) :
    has (emit x i j k a) b := by
  induction k with
  | zero =>
    rw [emit]
    exact q.resolve_right (by omega)
  | succ k ih =>
    rw [emit]
    by_cases g : a = i+k ∧ b = j
    · rw [g.1,g.2];exact push_here ..
    exact push_keep (ih (q.imp_right (fun y => by omega))) _ _

theorem quick_emit :
    Quick F (fun v : Box × ℕ × ℕ × ℕ => v.2.2.2)
      (fun v => emit v.1 v.2.1 v.2.2.1 v.2.2.2) := by
  refine Quick.loop (n:=fun v : Box × ℕ × ℕ × ℕ => v.2.2.2) (b:=fun v => v.2.2.2) (d:=fun _ => 0) (s:=fun v => emit v.1 v.2.1 v.2.2.1)
    (r:=fun x => push x.2 (x.1.1.2.1+x.1.2) x.1.1.2.2.1) (by circuit)
    (Quick.fixed _ Fixed.left) (Quick.fixed _ (by circuit)) (fun _ _ _ => rfl) (by simp)


end NR15.Buckets
