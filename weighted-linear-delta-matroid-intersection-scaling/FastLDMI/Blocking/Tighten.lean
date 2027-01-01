import FastLDMI.Blocking.Live
import FastLDMI.Blocking.RankTwo

/-!
All three monotonicity conditions of §8.2 after an extension. The old
reachability state suffices to check each call of `step`; no comparison
against a symbolic matrix is executed.
-/

namespace FastLDMI.Blocking.Root
variable {K X Y : Type} [Field K] {A : X → Y → K} {e f : X} {p q : Y}
variable {R S : Reach X}

structure Survives (R S : Reach X) (e f : X) : Prop where
  pivot : R.apart e f
  live : ∀ {u}, S.live u → R.live u
  keep : ∀ {u v}, S.apart u v → R.apart u v
  first : ∀ {u}, S.live u → R.apart u e
  second : ∀ {u}, S.live u → R.apart u f

namespace Survives

def remove (P : X → Prop) (e f : X) (x : X) : Prop :=
  P x ∧ x ≠ e ∧ x ≠ f

theorem start {P : X → Prop} (h : (Reach.start P).apart e f) :
    Survives (Reach.start P) (Reach.start (remove P e f)) e f where
  pivot := h
  live := fun l => l.1
  keep := fun a => ⟨a.1.1,a.2.1.1,a.2.2⟩
  first := fun l => ⟨l.1,h.1,l.2.1⟩
  second := fun l => ⟨l.1,h.2.1,l.2.2⟩

theorem step (h : Survives R S e f) (d : minor A e f p q ≠ 0) :
    Survives (R.push A) (S.push (reduce A e f p q)) p q := by
  have survive (c : Y) (a : A e c ≠ 0 ∨ A f c ≠ 0)
      (z : ∀ u, reduce A e f p q u c = 0) (x : Y)
      (live : (S.push (reduce A e f p q)).live x) : (R.push A).apart x c := by
    obtain ⟨u,l,n⟩ := live
    apply (R.push A).flip
    by_contra bad
    have dead {i j} (link : R.apart i j) : minor A i j c x = 0 :=
      not_ne_iff.mp fun m => bad ⟨i,j,link,m⟩
    exact n (reduce_col u c x (z u) a (dead (h.first l)) (dead (h.second l)) (dead h.pivot))
  refine ⟨⟨e,f,h.pivot,d⟩,?_,?_,survive p (minor_col d) (reduce_p d) _,
    survive q (minor_col (minor_swap d)) (reduce_q d) _⟩
  · rintro c ⟨u,l,n⟩
    by_contra bad
    have zero {x} (a : R.live x) : A x c = 0 := not_ne_iff.mp fun b => bad ⟨x,a,b⟩
    exact n (by simp [reduce,zero (h.live l),zero (R.left h.pivot),zero (R.right h.pivot)])
  · rintro c k ⟨u,v,link,m⟩
    by_contra bad
    have dead {i j} (a : R.apart i j) : minor A i j c k = 0 :=
      not_ne_iff.mp fun b => bad ⟨i,j,a,b⟩
    have l := S.left link
    have r := S.right link
    exact m (reduce_minor u v c k (dead (h.keep link)) (dead (h.first l))
      (dead (h.second l)) (dead (h.first r)) (dead (h.second r)) (dead h.pivot))

theorem first_dies (h : Survives R S e f) : ¬ S.live e := fun l => R.same _ (h.first l)
theorem second_dies (h : Survives R S e f) : ¬ S.live f := fun l => R.same _ (h.second l)

theorem colours (h : Survives R S e f) {c} (cok : R.Sound c) : S.Sound c :=
  fun _ _ g => cok (h.keep g)

theorem odd_passed (h : Survives R S e f) (x y : X) (old : ¬ R.apart x y) :
    ¬ S.apart x y := fun a => old (h.keep a)

end Survives

/-- Completion invariant for a whole row of the even centre. -/
def Passed (R : Reach X) (Q : X → X → K) (x : X) :=
  ∀ ⦃y⦄, R.apart x y → Q x y = 0

theorem Passed.keep {Q : X → X → K} {x : X} (h : Passed R Q x) (s : Survives R S e f) :
    Passed S (reduce Q e f e f) x := by
  intro y a
  have l := S.left a
  rw [reduce_untouched (h (s.first l)) (h (s.second l))]
  exact h (s.keep a)

theorem Passed.chosen (Q : X → X → K) (s : Survives R S e f) : Passed S Q e :=
  fun _ a => (s.first_dies (S.left a)).elim

end FastLDMI.Blocking.Root
