import NR15.Root.DfsTrace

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

def Edge (g : Graph) (i j : ℕ) := ∃ n < (g i).1, event g i n = j

def Late (g : Graph) (l : List ℕ) :=
  ∀ i ∈ l, ∀ j, Edge g i j → ∃ a b, l = a ++ i :: b ∧ j ∈ b

theorem ordered (y : Late g l) (z : l.Nodup) :
    l.Pairwise (fun i j => ¬Edge g j i) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have e (j) (m : j ∈ l) (k) (v : Edge g j k) :
        ∃ a b, l = a ++ j :: b ∧ k ∈ b := by
      obtain ⟨a,b,t,r⟩ := y j (.tail _ m) k v
      cases a with
      | nil =>
        obtain ⟨rfl,_⟩ := List.cons.inj t
        exact ((List.nodup_cons.mp z).1 m).elim
      | cons h a =>
        obtain ⟨_,q⟩ := List.cons.inj t
        exact ⟨a,b,q,r⟩
    refine List.pairwise_cons.mpr ⟨?_,ih e (List.nodup_cons.mp z).2⟩
    intro j m t
    obtain ⟨a,b,h,r⟩ := e j m i t
    exact (List.nodup_cons.mp z).1 (h.symm ▸ List.mem_append_right _ (.tail _ r))

abbrev Input := Graph × ℕ × ℕ
def first (x : Input) := Packed [full x.1 x.2.1] seed
def solution (x : Input) :=
  Flow.Stack.pop 0 (run x.1 x.2.2 (first x)).2.2

structure Access (g : Graph) (S : Finset ℕ) (i : ℕ) (n : ℕ) : Prop where
  order : ∃ r, Follows g r (insert i S)
  budget : load g (insert i S) ≤ n
  absent : i ∉ S
  lead : ∀ k ∈ S, Edge g i k

theorem Access.sorted (a : Access g S i n) :
    ∃ l : List ℕ, solution (g,i,n) = Flow.Stack.repr 0 l.reverse ∧
      l.Nodup ∧ l.toFinset = S ∧ l.Pairwise (fun j k => ¬Edge g j k) := by
  obtain ⟨r,y⟩ := a.order
  obtain ⟨u,l,t,b,c,d,_,_,z⟩ := route y (mem_insert_self ..) _ le_rfl _ _
    (initial _ _) (by simp) (fun _ m v => (not_le.mpr v m).elim) []
  have m : l.toFinset = insert i S := by
    refine Subset.antisymm c.2.1 (insert_subset (List.mem_toFinset.mpr d) ?_)
    intro j q
    obtain ⟨k,p,rfl⟩ := a.lead _ q
    obtain ⟨s,r,e,w⟩ := c.2.2.2.2 i d k p
    exact List.mem_toFinset.mpr (e.symm ▸ List.mem_append_right _ (.tail _ w))
  have zn : t ≤ n := by
    rw [m,show load g ([]:List ℕ).toFinset = 0 from by simp [load]] at z
    have := a.budget
    omega
  have b' : (run g n (first (g,i,n))).2.2 = Flow.Stack.repr 0 l := by
    change (run g n (Packed ((i,(g i).1)::[]) seed)).2.2 = _
    rw [← Nat.add_sub_of_le zn,run_add,b,none]
    exact c.1
  have h := ordered (g:=g) (l:=l)
    (fun j q k ⟨n,t,e⟩ => e ▸ c.2.2.2.2 _ q _ t) c.2.2.1
  cases l with
  | nil => simp at d
  | cons j l =>
    have m' : j = i := by
      by_contra ne
      have o : j ∈ S := (mem_insert.mp
        (m ▸ List.mem_toFinset.mpr List.mem_cons_self)).resolve_left ne
      exact (List.pairwise_cons.mp h).1 i ((List.mem_cons.mp d).resolve_left (Ne.symm ne))
        (a.lead j o)
    subst j
    obtain ⟨q,w⟩ := List.nodup_cons.mp c.2.2.1
    refine ⟨l.reverse,?_,by simpa,?_,?_⟩
    · simp only [solution,b',List.reverse_reverse,Flow.Stack.repr,Flow.Stack.remove]
    · rw [List.toFinset_reverse]
      rw [List.toFinset_cons] at m
      have v : i ∉ l.toFinset := by simpa using q
      have t := congrArg (fun x : Finset ℕ => x.erase i) m
      simpa [v,a.absent] using t
    exact List.pairwise_reverse.mpr (List.pairwise_cons.mp h).2

end Topology
end NR15.Root.Flag
