import FastLDMI.Window.Class.Merge

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open DTree Arms.Dag MM Blocking.Emit Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {κ : ℕ}
  {i j h : V} {l w : List V} {n k : ℕ} {q : V → ℤ} {c : ℤ}

/-! # Mergesort with paid splits and no assumptions on price magnitude -/

def divide (q : V → ℤ) : ℕ → ℕ → List V → Result (List V)
  | 0,_,_ => ⟨[],steps [.read,.jump,.write]⟩
  | k+1,n,l =>
    if n < 2 then ⟨l,steps [.read,.jump,.read,.jump,.read,.write]⟩
    else
      let p := DTree.Match.cutAt (n/2) l
      let a := divide q k (n/2) p.value.1
      let b := divide q k (n-n/2) p.value.2
      let r := weave q (n+1) a.value b.value
      ⟨r.value,p.cost+a.cost+b.cost+r.cost+steps [
        .read,.jump,.read,.jump,.read,.read,.add,.read,.read,.jump,.read,.read,.read,
        .read,.read,.jump,.read,.read,.read,.read,.add,.read,.read,.jump,.read,.read,
        .read,.add,.read,.read,.read,.read,.jump,.write]⟩

def Listed (q : V → ℤ) (l : List V) (r : List V) :=
  r.Perm l ∧ r.Pairwise (fun i j => q i ≤ q j)

omit [Fintype V] [DecidableEq V] in
theorem combine_lists {a b : List V} (x : Listed q l a) (y : Listed q w b) :
    Listed q (l++w) (a.merge b (testKey q)) := by
  refine ⟨(List.merge_perm_append _).trans (x.1.append y.1),?_⟩
  have r : (fun i j => q i ≤ q j) = (fun i j => testKey q i j = true) := by
    ext; simp [testKey]
  rw [r]
  exact List.pairwise_merge (fun _ _ _ u v => by
      simp [testKey] at *;exact le_trans u v)
    (fun i j => by simp [testKey,le_total]) _ _ (r ▸ x.2) (r ▸ y.2)

theorem sum_halves {k a b d m : ℕ}
    (x : a ≤ 6+100*d*(m/2)) (y : b ≤ 6+100*d*(m-m/2))
    (p : k ≤ 6+14*(m/2)) (h : 2 ≤ m) :
    k+a+b+(8+26*m)+34 ≤ 6+100*(d+1)*m := by
  have e := add_le_add x y
  rw [add_add_add_comm,← mul_add,Nat.add_sub_of_le (by omega)] at e
  rw [mul_add,add_mul,mul_one]
  omega

end
end FastLDMI.Gliding
