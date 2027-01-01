import FastLDMI.Arms.TF.Unique

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms
noncomputable section
namespace Fetch

open Dag
variable {n : ℕ} {K : Type} [Field K] [DecidableEq K] {k c : ℕ}
    {M : Fin n → Symbol (Fin n) K} {s t a w : Finset (Fin n)}
    {x : Symbol (Fin n) K} {u : List (Mark (Fin n) K)}
    {T : List (Fin n × Fin n)} {S : List (Script (Fin n) K)}
    {C : Dag.Board (Fin n) K}

/- Every step taken by a climb strictly decreases the index of any
remaining nonzero. Scan the row at each index just once. -/

def climb (M : Fin n → Symbol (Fin n) K) (s : Finset (Fin n)) :
    (k : ℕ) → k ≤ n → Symbol (Fin n) K → Finset (Fin n) → Measured (Finset (Fin n))
  | 0,_,_,a => ⟨a,steps [
      .read,.jump,.read]⟩
  | k+1,g,x,a =>
    let i : Fin n := ⟨k,g⟩
    let f := steps [
      .read,.jump,.read,.add,.read,.write,.read,.read,.read,.read,
      .jump,.jump,.read,.read,.read,.jump,.jump]
    if i ∈ s ∧ x.r i ≠ 0 then
      let v := climb M s k (Nat.le_of_succ_le g) (M i) (insert i a)
      ⟨v.result,f+steps [
      .read,.read,.read,.read,.write,.read,.jump,.read]+v.time⟩
    else
      let v := climb M s k (Nat.le_of_succ_le g) x a
      ⟨v.result,f+steps [
      .read,.read,.read,.jump,.read]+v.time⟩

theorem climb_time (g : k ≤ n) :
    (climb M s k g x a).time ≤ 30*k+3 := by
  induction k generalizing x a with
  | zero => simp [climb,steps]
  | succ k ih =>
    rw [climb]
    dsimp only
    split
    · specialize ih (Nat.le_of_succ_le g) (x:=M ⟨k,g⟩) (a:=insert ⟨k,g⟩ a)
      simp only [steps,List.length_cons,List.length_nil];omega
    specialize ih (Nat.le_of_succ_le g) (x:=x) (a:=a)
    simp only [steps,List.length_cons,List.length_nil];omega

theorem climb_valid (o : Ordered (view M 0)) (g : k ≤ n)
    (h : ∀ i ∈ s, x.r i ≠ 0 → i.val < k) :
    ∃ b, Climb (view M 0) s (x.atRow 0) b ∧ (climb M s k g x a).result = a ∪ b := by
  induction k generalizing x a with
  | zero =>
    exact ⟨∅,.stop (fun i w => by_contra (fun z => Nat.not_lt_zero _ (h i w z))),
      (union_empty a).symm⟩
  | succ k ih =>
    let i : Fin n := ⟨k,g⟩
    have r := Nat.le_of_succ_le g
    rw [climb]
    dsimp only
    split
    · rename_i b
      have e : High s (x.atRow 0) i := ⟨b.1,b.2,fun j u z => Nat.le_of_lt_succ (h j u z)⟩
      obtain ⟨w,d,f⟩ := ih (x:=M i) r (a:=insert i a) (fun j _ v => o.low i j v)
      exact ⟨_,.step e d,by rw [f,insert_union,union_insert]⟩
    rename_i b
    apply ih r
    intro j v z
    have y : j ≠ i := fun u => by subst j; exact b ⟨v,z⟩
    exact (lt_of_le_of_ne (show j ≤ i from Nat.le_of_lt_succ (h j v z)) (fun p => y (Fin.ext p)))

end Fetch

end
end FastLDMI.TS2
