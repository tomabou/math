import FastLDMI.Window.Work.Select

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open DTree Arms.Dag MM Blocking.Emit Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {κ : ℕ}
  {i j h : V} {l w : List V} {n k : ℕ} {q : V → ℤ} {c : ℤ}
  {s t : State V K} {D : Data V K} {M : Model D} {p : Keys V}
  {a b : Option V} {P R : Finset V} {e : Bank V K}

/-! # Permitted axes and pending work -/

structure Region (D : Data V K) (s : State V K) (P R : Finset V) : Prop where
  hub : ∀ i ∈ P, D.hub i ∈ P
  active : ∀ i, s.active i → s.tag i ∈ P
  side : ∀ i, 0 < s.stamp i → s.side i ∈ P
  lead : ∀ i, 0 < s.stamp i → i ∈ P
  support : ∀ i ∈ P, s.mode i = .off → i ∈ R

def Pending (D : Data V K) (s : State V K) (P : Finset V) (l : List V) :=
  ∀ i ∈ P, s.starts i ∨ s.waits D i → i ∈ l

namespace Region

theorem settled (u : Region D s P R) (v : s.Valid M) (g : Pending D s P []) :
    Settled M s P := by
  refine ⟨v,u.hub,?_,u.side,u.lead,?_,?_⟩
  · intro i m
    by_cases x : s.mode i = .off
    · rw [v.shape.off x]; exact u.hub _ m
    exact u.active _ x
  · exact fun i m x => List.not_mem_nil (g i m (.inl x))
  exact fun i m x => List.not_mem_nil (g i m (.inr x))

theorem full (v : s.Valid M) : Region D s univ univ :=
  ⟨fun _ _ => mem_univ _,fun _ _ => mem_univ _,fun _ _ => mem_univ _,fun _ _ => mem_univ _,
   fun _ _ _ => mem_univ _⟩

theorem empty [DecidableEq K] (D : Data V K) : Region D (initial D) ∅ ∅ :=
  ⟨by simp,fun _ x => (x rfl).elim,fun _ x => (Nat.lt_irrefl 0 x).elim,
    fun _ x => (Nat.lt_irrefl 0 x).elim,by simp⟩

variable (u : Region D s P R)
include u

theorem wake (v : s.Valid M) (m : i ∈ P) (x : s.starts i) :
    Region D (s.wake D i) P R := by
  refine ⟨u.hub,?_,u.side,u.lead,fun j n z => u.support j n (v.wake_live x z)⟩
  intro j a
  by_cases b : D.hub j = D.hub i
  · rw [(v.new_state b).1,State.keyOf]; split
    · exact u.hub _ m
    exact m
  rw [(v.other_state x b).1]
  exact u.active _ (by rwa [State.active,(v.other_state x b).2] at a)

omit [Fintype V] in
theorem merge (x : s.active j) : Region D (s.merge i j) P R := by
  refine ⟨u.hub,?_,u.side,u.lead,fun k m z => u.support _ m (State.merge_off z)⟩
  intro k z
  change (if s.tag k = s.tag i then s.tag j else s.tag k) ∈ P
  by_cases e : s.tag k = s.tag i
  · rw [if_pos e]; exact u.active _ x
  rw [if_neg e]
  by_cases y : s.tag k = s.tag j
  · rw [y]; exact u.active _ x
  exact u.active _ (by simpa [State.active,State.mode,State.merge,State.join,e,y] using z)

theorem post [DecidableEq K] (m : i ∈ P) (x : s.waits D i) :
    Region D (s.commit D i) P R := by
  refine ⟨u.hub,u.active,?_,?_,u.support⟩
  · intro j z
    by_cases b : j = i
    · subst j; simp only [State.commit,if_pos rfl]; exact u.active _ x.active
    rw [State.stamp_old b] at z
    simp only [State.commit,if_neg b]
    exact u.side _ z
  intro j z
  by_cases b : j = i
  · exact b.symm ▸ m
  exact u.lead _ (by rwa [State.stamp_old b] at z)

end Region

end
end FastLDMI.Gliding
