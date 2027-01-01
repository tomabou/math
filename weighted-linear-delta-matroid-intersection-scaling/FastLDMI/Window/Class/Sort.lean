import FastLDMI.Window.Class.Divide

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open DTree Arms.Dag MM Blocking.Emit Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {κ : ℕ}
  {i j h : V} {l w : List V} {n k : ℕ} {q : V → ℤ} {c : ℤ}

omit [Fintype V] [DecidableEq V] in
theorem divided (q : V → ℤ) {d : ℕ} (x : l.length = n) (y : n < k) (p : n ≤ 2^d) :
    Listed q l (divide q k n l).value ∧ (divide q k n l).cost ≤ 6+100*d*n := by
  induction k generalizing n l d with
  | zero => omega
  | succ k ih =>
    rw [divide]
    split
    · rename_i m
      refine ⟨⟨List.Perm.refl _,?_⟩,Nat.le_add_right _ _⟩
      rcases l with _ | ⟨i,_|⟨j,l⟩⟩
      · simp
      · simp
      simp at x; omega
    rename_i m
    cases d with
    | zero => rw [pow_zero] at p; omega
    | succ d =>
      rw [pow_succ] at p
      have g : (l.take (n/2)).length = n/2 := by rw [List.length_take,x];omega
      have h : (l.drop (n/2)).length = n-n/2 := by rw [List.length_drop,x]
      obtain ⟨a,b⟩ := ih (d:=d) g (by omega) (by omega)
      obtain ⟨c,e⟩ := ih (d:=d) h (by omega) (by omega)
      obtain ⟨r,t⟩ := DTree.Match.cutAt_ok (n/2) l
      dsimp only
      rw [r]
      dsimp only
      have w := a.1.length_eq.trans g
      have u := c.1.length_eq.trans h
      obtain ⟨v,k₀⟩ := weave_spec q (l := (divide q k (n/2) (l.take (n/2))).value)
        (w := (divide q k (n-n/2) (l.drop (n/2))).value) (n := n+1) (by rw [w,u];omega)
      rw [v]
      rw [w,u,Nat.add_sub_of_le (by omega)] at k₀
      have p₀ := combine_lists a c
      rw [List.take_append_drop] at p₀
      refine ⟨p₀,?_⟩
      have t₀ := sum_halves b e t (by omega)
      exact le_trans (Nat.add_le_add_right (Nat.add_le_add_left k₀ _) 34) t₀

def sort (q : V → ℤ) (l : List V) :=
  let n := Seq.count l
  let r := divide q (n.value+1) n.value l
  (⟨r.value,n.cost+r.cost+steps [.read,.jump,.read,.read,.add,.read,.read,.read,.jump,.write]⟩ :
    Result (List V))

omit [Fintype V] [DecidableEq V] in
theorem sort_ok (q : V → ℤ) (l : List V) :
    Listed q l (sort q l).value ∧ (sort q l).cost ≤ 19+110*(l.length.log2+1)*l.length := by
  simp only [sort,Seq.count_eq,steps,List.length_cons,List.length_nil]
  obtain ⟨e,w⟩ := divided q (l := l) rfl (Nat.lt_succ_self _) Nat.lt_log2_self.le
  exact ⟨e,by nlinarith [Nat.zero_le (l.length.log2*l.length)]⟩

end
end FastLDMI.Gliding
