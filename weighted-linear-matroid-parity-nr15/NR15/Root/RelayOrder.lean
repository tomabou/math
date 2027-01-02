import NR15.Root.Relay

/-! Lexicographic order and the DAG invariant after inserting a relay. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Relay.Block
open DP Finset
variable {F : Type} [Field F] {P Q R V D : Finset ℕ} {A : Columns F} {a b x : Col F}
  {i j h k : ℕ} (u : Block R V D h k)
include u

theorem covers (s : P ⊆ R) (t : Q ⊆ R) :
    Covers (lift D h P) (lift D h Q) ↔ Covers P Q := by
  constructor
  · intro e i hi ni
    have n : i ∉ lift D h P := by
      rw [u.mem]; simp [u.ne (t hi),ni]
    obtain ⟨j,hj,m,lt⟩ := e i (u.mem.mpr (Or.inl hi)) n
    rcases u.mem.mp hj with hj|⟨rfl,g⟩
    · exact ⟨j,hj,fun q => m (u.mem.mpr (Or.inl q)),lt⟩
    have outside : ∀ j ∈ Q, j ∉ D := fun j a b =>
      m (u.mem.mpr (Or.inr ⟨rfl,⟨j,mem_inter.mpr ⟨a,b⟩⟩⟩))
    obtain ⟨j,hj⟩ := g
    obtain ⟨p,d⟩ := mem_inter.mp hj
    have neq : i ≠ j := fun e => ni (e ▸ p)
    exact ⟨j,p,fun q => outside _ q d,lt_of_le_of_ne
      (le_of_not_gt (fun z => outside _ hi (u.gap _ d _ (t hi) z lt))) neq⟩
  · intro e i hi ni
    have n : i ∉ P := fun p => ni (u.mem.mpr (Or.inl p))
    have start (l) (hl : l ∈ Q) (nl : l ∉ P) :
        ∃ j ∈ lift D h P, j ∉ lift D h Q ∧ l < j ∧ j ∈ P := by
      obtain ⟨j,hj,hq,lt⟩ := e _ hl nl
      exact ⟨j,u.mem.mpr (Or.inl hj),by rw [u.mem]; simp [hq,u.ne (s hj)],lt,hj⟩
    rcases u.mem.mp hi with g|⟨rfl,⟨l,hl⟩⟩
    · obtain ⟨j,hj,m,lt,_⟩ := start i g n
      exact ⟨j,hj,m,lt⟩
    have outside : ∀ j ∈ P, j ∉ D := fun j a b =>
      ni (u.mem.mpr (Or.inr ⟨rfl,⟨j,mem_inter.mpr ⟨a,b⟩⟩⟩))
    obtain ⟨g,d⟩ := mem_inter.mp hl
    obtain ⟨j,hj,m,lt,p⟩ := start l g (fun y => outside _ y d)
    exact ⟨j,hj,m,u.after d (s p) (outside _ p) lt⟩

theorem ordered (v : Ordered R V) : Ordered (insert h R) (insert h V) := by
  intro i hi ni j hj
  rw [mem_insert,not_or] at ni
  have a := (mem_insert.mp hi).resolve_left ni.1
  rcases mem_insert.mp hj with rfl|m
  · exact lt_trans (v i a ni.2 k (u.transit u.base)) (u.later k u.base)
  exact v i a ni.2 j m

theorem triangle (sub : V ⊆ R) (g : Triangle R V A) (d : ∀ j ∈ V, Copy D k (A j)) :
    Triangle (insert h R) (insert h V) (move D h k A) := by
  intro j hj i hi l
  unfold move
  split
  · rename_i e; subst j
    exact ite_eq_right (fun t => (u.later i t).not_ge l)
  rename_i ne
  have m := (mem_insert.mp hj).resolve_left ne
  unfold carry
  split
  · rename_i e; subst i
    by_cases b : j ∈ D
    · rw [← d j m _ b]
      exact g j m j (u.live b) le_rfl
    exact g j m k (u.live u.base) (le_of_not_gt fun lt => (u.after u.base (sub m) b lt).not_ge l)
  rename_i n
  split
  · rfl
  exact g j m i ((mem_insert.mp hi).resolve_left n) l

theorem alive (g : Alive R V A) (d : ∀ j ∈ V, Copy D k (A j)) :
    Alive (insert h R) (insert h V) (move D h k A) := by
  intro j hj
  unfold move
  split
  · exact ⟨k,mem_insert_of_mem (u.live u.base),by simp [wire,u.base]⟩
  rename_i ne
  have m := (mem_insert.mp hj).resolve_left ne
  obtain ⟨i,hi,p⟩ := g j m
  by_cases b : i ∈ D
  · exact ⟨h,mem_insert_self _ _,by simpa [carry,d j m i b] using p⟩
  exact ⟨i,mem_insert_of_mem hi,by simpa [carry,u.ne hi,b] using p⟩

end NR15.Root.Relay.Block
