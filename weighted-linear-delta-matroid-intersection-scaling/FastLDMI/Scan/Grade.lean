import FastLDMI.Scan

/-!
# Homogeneity and parity of the executable first-contact search

The proof follows the same fold as the executable program. A trial
combines positions at the same price, and each wake-up can reach only
stars of the source parity.
-/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Scan
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {D : Data V K} {M : Model D} {s t : State V K} {q : V → ℤ} {c : ℤ}
  {i j : V} {a : Option V}

structure Priced (D : Data V K) (q : V → ℤ) (c : ℤ) : Prop where
  star : ∀ i, q (D.hub i) % 2 = q i % 2
  source : ∀ i, D.c i ≠ 0 → q i = -c
  edge : ∀ i j, D.B i j ≠ 0 → q i = -q j

namespace State
structure Graded (s : State V K) (q : V → ℤ) (c : ℤ) : Prop where
  live : ∀ i, s.active i → q i % 2 = c % 2
  correct : ∀ i, 0 < s.stamp i → s.coeff i ≠ 0 → q (s.side i) = q i

namespace Graded
variable (u : Priced D q c) (h : s.Valid M) (g : s.Graded q c)
include u h g

omit h u in
theorem mono (m : 0 < s.stamp i) (t : s.vector i j ≠ 0) : q j = q i := by
  by_cases x : j = i
  · rw [x]
  by_cases y : j = s.side i
  · subst j
    apply g.correct _ m
    intro zero; exact t (by simp [vector,col,zero,x])
  exact (t (by simp [vector,col,x,y])).elim

theorem price (k : s.known a) :
    ∃ w, w % 2 = c % 2 ∧ ∀ i, s.row D a i ≠ 0 → q i = w := by
  cases a with
  | none => exact ⟨-c,by omega,u.source⟩
  | some j =>
    have m : 0 < s.stamp j := k
    have p := g.live _ (h.eligible m).active
    refine ⟨-q j,by omega,fun i n => ?_⟩
    by_contra y
    apply n
    refine sum_eq_zero fun r _ => ?_
    by_contra a
    obtain ⟨b,t⟩ := mul_ne_zero_iff.mp a
    exact y ((u.edge _ _ b).trans (congrArg Neg.neg (g.mono m t)))

theorem ratio (t : s.active i) (n : s.ratio D i ≠ 0) : q (s.tag i) = q i := by
  obtain ⟨_,_,m⟩ := g.price u h (h.prev t)
  have f : s.row D (s.parent i) i ≠ 0 := fun y => n (by rw [State.ratio,y,zero_div])
  exact (m _ (h.label_touch t)).trans (m _ f).symm

theorem normal (n : s.label D i ≠ 0) : q (s.tag i) = q i := by
  unfold label at n
  split at n
  · exact g.ratio u h (i := i) (by simp [active, *]) n
  contradiction

theorem wake (m : s.starts i) : (s.wake D i).Graded q c := by
  refine ⟨fun j a => ?_,g.correct⟩
  by_cases e : D.hub j = D.hub i
  · obtain ⟨w,p,b⟩ := g.price u h (h.book.exists_at m.2)
    rw [← u.star,e,u.star,b i (h.book.contact m.2),p]
  · apply g.live _
    unfold active at *
    rwa [← (h.other_state m e).2]

omit h u in
theorem merge (m : s.active i) (n : s.active j) : (s.merge i j).Graded q c := by
  refine ⟨fun k a => g.live k ?_,g.correct⟩
  intro z
  have b : s.tag k ≠ s.tag i := fun e => m ((has_tag e).1.symm.trans z)
  have y : s.tag k ≠ s.tag j := fun e => n ((has_tag e).1.symm.trans z)
  apply a
  simpa only [State.merge,join,mode,if_neg b,if_neg y] using z

omit u g in
theorem known_active (m : s.active i) (p : s.known a) : s.active (a.getD i) := by
  cases a with
  | none => exact m
  | some j => exact (h.eligible (i := j) p).active

omit u in
theorem up (m : s.active i) : (s.up i).Graded q c :=
  g.merge m (known_active h m (h.prev m))

omit u in
theorem resolve (m : s.active i) (p : s.known a) : (s.resolve i a).Graded q c := by
  have l := known_active h m p
  dsimp only [State.resolve]
  split_ifs
  · exact g.up h m
  · exact g.up h m
  · exact g.up h l
  · exact g.merge l m

variable [DecidableEq K]

theorem commit (m : s.active i) : (s.commit D i).Graded q c := by
  refine ⟨g.live,fun j y z => ?_⟩
  by_cases b : j = i
  · subst j
    simp only [State.commit,if_pos rfl] at z ⊢
    exact g.ratio u h m z
  · simp only [State.commit,if_neg b] at y z ⊢
    exact g.correct _ y z

theorem next (m : s.Next D (some t)) : t.Graded q c := by
  cases m with
  | wake i v => exact g.wake u h v
  | commit i v _ => exact g.commit u h v.2.active
  | resolve i a v y => exact g.resolve h v.2.active y.1.1

theorem steps (d : Axis V) (l : List V) : (s.steps D d l).Graded q c := by
  induction l generalizing s with
  | nil => exact g
  | cons i l ih =>
    change ((s.advance D d).steps D d l).Graded q c
    rcases s.advances D d with z|⟨_,r⟩
    · exact ih (h.advance z).1 (g.next u h z)
    rw [r]; exact ih h g

end Graded
end State

theorem Priced.run [DecidableEq K] (u : Priced D q c) (a : Proper D) (d : Axis V) :
    (output d D).Graded q c := by
  have g : (initial D).Graded q c := by
    constructor <;> intros <;> simp_all [initial,State.active,State.mode]
  exact g.steps u (initial_valid a.facts) d _

end FastLDMI.Scan
