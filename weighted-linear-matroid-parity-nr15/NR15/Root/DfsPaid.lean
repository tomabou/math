import NR15.Root.DfsGraph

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

def sorted (n m : ℕ) (f : ℕ → Punch) := solution (graph n f,m,n+m+1)

theorem pay_sorted {X J : Type} {a : J → X} {T : J → ℝ} {n m : X → ℕ}
    {f : X × ℕ → Punch} (q : Fixed F n) (u : Fixed F m) (v : Fixed F f)
    (b : Budget T) (h : ∀ i, ((n (a i)+m (a i)+1:ℕ):ℝ) ≤ T i) :
    Paid F a (fun i => sorted (n (a i)) (m (a i)) (fun j => f (a i,j))) T := by
  have l := Fixed.var (X:=(X × ℕ) × Graph) (F:=F)
  have y := DNS.payScan q (show Fixed F (fun _ : X => base) by circuit)
    ((l.snd.pair (l.fst.seq v)).seq
      (show Fixed F (fun p : Graph × Punch => add p.1 p.2) by circuit)) b
    (a:=a) (fun i => le_trans (by push_cast; linarith : (n (a i) : ℝ) ≤
      ((n (a i)+m (a i)+1:ℕ):ℝ)) (h i))
  have e := (q.paid a b).pair (u.paid a b)
  have a' := y.pair ((u.paid a b).pair (e.thenFixed
    (show Fixed F (fun z : ℕ × ℕ => z.1+z.2+1) by circuit) b))
  exact a'.seq (pay_solution b h)

theorem order_iff {g : Graph} {S : Finset ℕ}
    (d : l.toFinset = S) (_q : l.Nodup)
    (o : l.Pairwise (fun i j => ¬Edge g i j))
    (y : ∀ i ∈ S, ∀ j, Edge g i j → j ∈ S ∧ i ≠ j) :
    ∃ r, Follows g r S := by
  refine ⟨fun i => l.idxOf i,?_⟩
  intro i t k b
  let j := event g i k
  have z : Edge g i j := ⟨k,b,rfl⟩
  obtain ⟨m,n⟩ := y _ t _ z
  refine ⟨m,?_⟩
  rw [← d,List.mem_toFinset] at t m
  have hi := List.idxOf_lt_length_of_mem t
  have hj := List.idxOf_lt_length_of_mem m
  change l.idxOf j < l.idxOf i
  by_contra! ne
  rcases ne.eq_or_lt with e|p
  · have b := List.getElem_idxOf hi
    have z := congrArg l.get (show (⟨_,hi⟩ : Fin l.length) = ⟨_,hj⟩ from Fin.ext e)
    exact n (b.symm.trans (z.trans (List.getElem_idxOf hj)))
  have w := List.pairwise_iff_getElem.mp o _ _ hi hj p
  rw [List.getElem_idxOf hi,List.getElem_idxOf hj] at w
  exact w z

theorem access {f : ℕ → Punch}
    (l : List ℕ) (v : l.toFinset = S) (b : l.Nodup)
    (a : S ⊆ range m)
    (e : ∀ i ∈ S, Edge (graph n f) m i)
    (y : ∀ i ∈ S, ∀ j, Edge (graph n f) i j → j ∈ S ∧ i ≠ j)
    (z : ∀ j, Edge (graph n f) m j → j ∈ S)
    (o : l.Pairwise (fun i j => ¬Edge (graph n f) i j)) :
    Access (graph n f) S m (n+m+1) := by
  have r : m ∉ S := fun t => lt_irrefl _ (mem_range.mp (a t))
  refine ⟨?_,?_,r,e⟩
  · apply order_iff (l:=l++[m]) (by simp [v])
      (b.append (by simp) (by simpa [←v] using (show m ∉ l from fun u => r (v ▸ List.mem_toFinset.mpr u)))) _ _
    · refine List.pairwise_append.mpr ⟨o,by simp,?_⟩
      intro j h i g p
      rw [List.mem_singleton] at g
      subst i
      exact r (y _ (v ▸ List.mem_toFinset.mpr h) _ p).1
    intro i t j h
    rcases mem_insert.mp t with rfl|t
    · exact ⟨mem_insert_of_mem (z _ h),fun b => r (b.symm ▸ z _ h)⟩
    exact ⟨mem_insert_of_mem (y _ t _ h).1,(y _ t _ h).2⟩
  refine (graph_load _ _).trans ?_
  rw [card_insert_of_notMem r,← add_assoc]
  exact Nat.add_le_add_right (Nat.add_le_add_left
    ((card_le_card a).trans (card_range _).le) _) _

end Topology
end NR15.Root.Flag
