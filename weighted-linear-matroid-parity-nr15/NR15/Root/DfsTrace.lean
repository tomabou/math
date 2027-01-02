import NR15.Root.DfsStack

/-! Linear-time postorder of a sparse graph, with repeated edges allowed. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag
open NR53 NR15.Run Finset
namespace Topology
open Flow
variable {F : Type} [Field F] [DecidableEq F] {n m i j k : ℕ}

variable {d u v : Output} {g : Graph} {p q : List Frame}
    {r : ℕ → ℕ} {l w : List ℕ} {S V : Finset ℕ}

theorem Log.push (m : Log g S l d) (y : i ∈ S) (b : i ∉ l)
    (h : ∀ n < (g i).1, event g i n ∈ l) :
    Log g S (i::l) (finish i d) := by
  refine ⟨by rw [finish,Flow.Stack.repr,← m.1],
    by rw [List.toFinset_cons]; exact insert_subset y m.2.1,
    List.nodup_cons.mpr ⟨b,m.2.2.1⟩,?_,?_⟩
  · intro j
    by_cases n : i = j
    · simp [finish,n]
    simp only [finish,store_other _ _ (Ne.symm n),m.2.2.2.1,List.mem_cons,Ne.symm n,
      false_or]
  intro j t k e
  rcases List.mem_cons.mp t with rfl|t
  · exact ⟨[],l,rfl,h _ e⟩
  obtain ⟨a,b,f,u⟩ := m.2.2.2.2 j t k e
  exact ⟨i::a,b,by rw [f]; rfl,u⟩

def Route (g : Graph) (r : ℕ → ℕ) (S : Finset ℕ) (i : ℕ) :=
  ∀ (n : ℕ), n ≤ (g i).1 → ∀ (l : List ℕ) (d : Output), Log g S l d → i ∉ l →
    (∀ k, n ≤ k → k < (g i).1 → event g i k ∈ l) → ∀ p : List Frame,
    ∃ u w t, run g t (Packed ((i,n)::p) d) = Packed p u ∧ Log g S w u ∧
      i ∈ w ∧ l ⊆ w ∧ (∀ j ∈ w, j ∈ l ∨ r j ≤ r i) ∧
      t + load g l.toFinset + (g i).1 = n + load g w.toFinset

theorem run_one (g : Graph) (s : State) : run g 1 s = advance g s := rfl
theorem route_at (a : Follows g r S) (b : i ∈ S)
    (ih : ∀ j ∈ S, r j < r i → Route g r S j) : Route g r S i := by
  intro n
  induction n with
  | zero =>
    intro _ l d m e y p
    refine ⟨finish i d,i::l,1,end_at ..,m.push b e (fun k => y k (Nat.zero_le _)),
      List.mem_cons_self,List.subset_cons_of_subset _ (List.Subset.refl _),?_,?_⟩
    · intro j t
      rcases List.mem_cons.mp t with rfl|z
      · exact .inr le_rfl
      exact .inl z
    rw [List.toFinset_cons,load,load,sum_insert (by simpa using e)]
    omega
  | succ n ih' =>
    intro n' l d m e y p
    let j := event g i n
    obtain ⟨c,f⟩ := a _ b n n'
    have next (w : List ℕ) (h : j ∈ w) (s : l ⊆ w) :
        ∀ k, n ≤ k → k < (g i).1 → event g i k ∈ w := by
      intro k l z
      by_cases y₁ : n = k
      · subst k; exact h
      exact s (y k (by omega) z)
    by_cases z : j ∈ l
    · obtain ⟨u,w,t,r,v,j',l',e',h⟩ :=
        ih' (Nat.le_of_succ_le n') l d m e (next _ z (List.Subset.refl _)) p
      refine ⟨u,w,1+t,?_,v,j',l',e',by omega⟩
      rw [run_add,run_one,continue_at g i n p d,
        ite_eq_left ((m.2.2.2.1 _).mpr z),r]
    obtain ⟨u,w,t,R,L,J,N,A,B⟩ := ih j c f _ le_rfl _ _ m z
      (fun k h h' => False.elim (not_le.mpr h' h)) ((i,n)::p)
    have nw : i ∉ w := fun h => (not_le.mpr f) ((A _ h).resolve_left e)
    obtain ⟨u',w',t',R',L',J',N',A',B'⟩ :=
      ih' (Nat.le_of_succ_le n') _ _ L nw (next _ J N) p
    refine ⟨u',w',1+t+t',?_,L',J',(fun _ t => N' (N t)),?_,by omega⟩
    · rw [run_add,run_add,run_one,continue_at g i n p d,
        ite_eq_right (mt (m.2.2.2.1 _).mp z),full,R,R']
    intro k h
    rcases A' _ h with g|g
    · exact (A _ g).imp_right (fun q => q.trans (le_of_lt f))
    exact .inr g

theorem route (a : Follows g r S) (b : i ∈ S) : Route g r S i := by
  suffices ∀ n, ∀ i ∈ S, r i = n → Route g r S i from this (r i) i b rfl
  intro n
  induction n using Nat.strong_induction_on
  rename_i n ih
  intro j t e
  subst n
  exact route_at a t (fun _ m p => ih _ p _ m rfl)

end Topology
end NR15.Root.Flag
