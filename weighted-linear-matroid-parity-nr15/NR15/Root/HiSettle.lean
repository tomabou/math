import NR15.Root.HiRelax

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 Finset
open scoped Classical

namespace Search
variable {X : Type} {G : Graph X} {x : X} {u i j k : ℕ} {s t : State}

structure Frame (G : Graph X) (x : X) (u k : ℕ) (s t : State) : Prop where
  legal : Legal G x t
  mono : ∀ i, (s.1 i).1 ≤ (t.1 i).1
  stable : ∀ i, done t i → (t.1 i).1 = (s.1 i).1
  settled : ∀ i, done t i ↔ done s i ∨ i = u
  closed : ∀ l < k, (s.1 u).1 ≤ (t.1 (G.dst x u l)).1 + G.fee x u l

theorem Ready.frame (r : Ready G x s) (ok : G.OK x) (w : 0 < top G x s)
    (e : u = head G x s) (hk : k ≤ G.deg x u) :
    Frame G x u k s (run G x u s k) := by
  have h : u < G.n x ∧ s.2 u = top G x s := by rw [e];exact maximum w
  have eq : (s.1 u).1 = top G x s :=
    ((r.live _ h.1).resolve_left (by omega)).symm.trans h.2
  induction k with
  | zero =>
    change Frame G x u 0 s (s.1,store s.2 u 0)
    have c : ∀ i, done (s.1,store s.2 u 0) i ↔ done s i ∨ i = u := by
      intro i
      by_cases y : i = u
      · subst i;simp [done,eq,w]
      simp [done,store_other _ _ y,y]
    refine ⟨⟨r.toTentative,?_,?_⟩,fun _ => le_rfl, fun _ _ => rfl,c,by simp⟩
    · intro i hi
      by_cases y : i = u
      · subst i;simp
      simpa only [store_other _ _ y] using r.live i hi
    intro i hi d j hj
    by_cases y : j = u
    · subst j;simp
    simp only [store_other _ _ y]
    rcases (c i).mp d with z|rfl
    · exact r.past i hi z j hj
    rw [eq]
    exact top_le.mp le_rfl _ hj
  | succ k ih =>
    have a := ih (by omega)
    let t := run G x u s k
    have dt : done t u := (a.settled u).mpr (.inr rfl)
    have m : ∀ i < G.n x, done t i → (t.1 u).1 ≤ (t.1 i).1 := by
      intro i hi d
      rw [a.stable i d,a.stable u dt]
      rcases (a.settled i).mp d with z|rfl
      · rw [eq,←h.2];exact r.past i hi z _ h.1
      exact le_rfl
    have p := a.legal.relax ok h.1 dt m hk
    refine ⟨p.legal,fun i => (a.mono i).trans (p.mono i),?_,
      fun i => (p.settled i).trans (a.settled i),?_⟩
    · intro i d
      have b := (p.settled i).mp d
      exact (p.stable i b).trans (a.stable i b)
    intro l hl
    rcases Nat.lt_succ_iff_lt_or_eq.mp hl with z|rfl
    · exact (a.closed l z).trans (Nat.add_le_add_right (p.mono _) _)
    exact (a.stable _ dt).symm.le.trans p.closed

theorem Ready.pass (r : Ready G x s) (ok : G.OK x) (w : 0 < top G x s) :
    Ready G x (pass G x s) ∧ ∀ i, done (pass G x s) i ↔ done s i ∨ i = head G x s := by
  have a := r.frame ok w rfl le_rfl
  refine ⟨⟨a.legal,?_⟩,a.settled⟩
  intro i hi d k hk
  unfold Search.pass
  dsimp only
  rw [a.stable i d]
  rcases (a.settled i).mp d with z|rfl
  · exact (r.closed i hi z k hk).trans (Nat.add_le_add_right (a.mono _) _)
  exact a.closed _ hk

end Search
end NR15.Root.High
