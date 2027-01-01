import FastLDMI.Blocking.StripsRun
import FastLDMI.Blocking.Root

/-! Transfer all feasible choices and all one-pair extensions between
a graded root and its even rectangular presentation. -/

namespace FastLDMI.Blocking.Root
open LDMI Finset

variable {U K : Type} [Field K] [DecidableEq U]
    {G : Records U K} {S X Y J Q : Finset U} {d k n m : ℕ} {i j : U}
    {s : Shape n} {a : s.Tape U} {w : Web K s} {f : Fin m → U}
    {P : s.Slice → Finset U}
variable [Fintype U] {u : Board K s} {z : s.Masks × ℕ} {r g : ℕ}

def middle (G : Records U K) (f : Fin n → U) : Fin n → Fin n → K :=
  fun i j => G.A (f i) (f j)

structure Displayed (G : Records U K) (S : Finset U) (d : ℕ) (a : s.Tape U)
    (u : Board K s) : Prop where
  frame : Frame G S d
  info : Registered G S d a
  skew : Skew u.2
  full : ∀ x, s.Feasible K u x ↔ Reg G.A (both G (s.printed a x))

theorem Laid.finish (e : Laid G S d d a w P) :
    Displayed G S d a (w,middle G (s.lastKey a)) := by
  refine ⟨e.frame,e.info,⟨fun _ => G.alt.diag _,fun _ _ => G.alt.skew _ _⟩,?_⟩
  intro x
  rw [← e.complete]
  refine even_display e.strips G.alt _ _ e.info.cap.inj (fun _ _ => rfl) ?_ _
  intro y i h j
  apply G.zero
  rw [e.row,e.frame.even]
  have := e.interval y i h
  omega

structure Grant (G : Records U K) (S : Finset U) (r : ℕ) (J Q : Finset U) (g : ℕ) : Prop where
  sources : J ⊆ S
  pairs : Paired G.m Q
  sub : Q ⊆ G.E
  regular : Reg G.A (J ∪ Q)
  count : J.card = 2*g
  limit : g ≤ r
  blocked : g < r → ∀ J' Q', J ⊆ J' → J' ⊆ S → J'.card = J.card+2 →
    Q ⊆ Q' → Paired G.m Q' → Q' ⊆ G.E → ¬ Reg G.A (J' ∪ Q')
  gains : 0 < r → ∀ J' Q', J' ⊆ S → J'.card = 2 →
    Paired G.m Q' → Q' ⊆ G.E → Reg G.A (J' ∪ Q') → 0 < g

namespace Displayed
variable (e : Displayed G S d a u)
include e

theorem inverse (j : J ⊆ S) (p : Paired G.m Q) (h : Q ⊆ G.E)
    (v : Reg G.A (J ∪ Q)) :
    ∃ y, s.printed a y = half G d J Q ∧ s.terminals y = J.card ∧ s.Feasible K u y := by
  obtain ⟨t,c,w⟩ := e.frame.choose j h p
  obtain ⟨y,g⟩ := e.info.cover _ t
  refine ⟨y,g,by rw [e.info.terminals,g,c],?_⟩
  rw [e.full,g,split_both t,c,w]
  exact v

theorem extension {x : s.Slice} (j : J ⊆ S) (p : Paired G.m Q) (h : Q ⊆ G.E)
    (v : Reg G.A (J ∪ Q)) (m : s.printed a x ⊆ half G d J Q)
    (c : J.card = s.terminals x+2) :
    ¬ Blocked K s u x := by
  obtain ⟨t,l,b⟩ := e.frame.choose j h p
  let Y := half G d J Q \ s.printed a x
  obtain ⟨y,r⟩ := e.info.cover Y (sdiff_subset.trans t)
  have z : s.printed a (s.join x y) = half G d J Q := by
    rw [Shape.joined,r]
    exact union_sdiff_of_subset m
  have fit : s.Feasible K u (s.join x y) := by
    rw [e.full,z,split_both t,l,b]; exact v
  have q : s.Separate x y := Shape.apart (a:=a) (by rw [r]; exact disjoint_sdiff_self_right)
  have count := q.count
  have eq : s.terminals (s.join x y) = J.card := by rw [e.info.terminals,z,l]
  exact fun stop => stop y q (by omega) fit

theorem grant (v : AnswerOK K s u r z) :
    let X := s.printed a (s.marked z.1)
    Grant G S r (X ∩ S) (twins G X) z.2 := by
  let x := s.marked z.1
  let X := s.printed a x
  have fit := (e.full x).mp v.regular
  rw [split_both (e.info.sub x)] at fit
  refine ⟨inter_subset_right,twins_pair _ _,twins_sub _ _,fit,
    (e.info.terminals x).symm.trans v.count,v.limit,?_,?_⟩
  · intro small J Q ax j c bx p h reg
    have m : X ⊆ half G d J Q := by
      unfold X
      rw [← e.frame.recover (e.info.sub x)]
      exact union_subset_union ax (filter_subset_filter _ bx)
    exact e.extension j p h reg m (by rw [e.info.terminals]; exact c) (v.maximal small)
  intro big J Q j c p h reg
  obtain ⟨y,_,len,q⟩ := e.inverse j p h reg
  obtain ⟨u,v',_⟩ := Shape.Feasible.can e.skew q (len.trans c)
  exact v.gains big (fun done => done u v')

end Displayed

end FastLDMI.Blocking.Root
