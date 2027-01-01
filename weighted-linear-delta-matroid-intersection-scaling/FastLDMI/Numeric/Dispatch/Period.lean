import FastLDMI.Numeric.Dispatch.Ends

/-!
# One observation period and its boundary

Termination of the outer control will use three nonincreasing counters.
At least one strictly decreases at each boundary. The observation proof
uses the snapshot immediately before the final search in the period.
-/

open Finset LDMI LDMI.Check

namespace FastLDMI.Numeric.Dispatch

open Scaling Machine

structure Panel where
  window : Window
  events : List Event
  charge : Bill

namespace Engine

variable {I K X : Type} {t m : ℕ} (E : Engine t m I K X)

inductive Epoch : Node t m X → Node t m X → Clock → Prop where
  | go {x u v y r a c d}
      (openRun : E.Opening x u a)
      (loop : E.Loop (E.window x) u v r c)
      (finish : E.Finish r v y d) :
      Epoch x y (a+c+d)

variable {E} {x base u v y l : Node t m X} {r : Route m} {a c d k : Clock}
    {w : Window} {es : List Event} {q : Bill} {p : Panel}

theorem Epoch.unique (det : Deterministic E.op)
    (h : E.Epoch x y a) (g : E.Epoch x l k) : y = l ∧ a = k := by
  cases h with
  | go i j n =>
    cases g with
    | go i' j' n' =>
      obtain ⟨rfl,rfl⟩ := i.unique det i'
      obtain ⟨rfl,rfl,rfl⟩ := j.unique det j'
      obtain ⟨rfl,rfl⟩ := n.unique det n'
      exact ⟨rfl,rfl⟩

variable [Fintype I] [DecidableEq I] [Field K]
    {A : Mat (Axes (Fin t) I) K} {b : I → ℤ}

structure Exit (E : Engine t m I K X) (b : I → ℤ) (r : Route m)
    (x y : Node t m X) : Prop where
  neutral : E.Neutral b x y
  live : E.live y ⊆ E.live x
  size : y.tree.verts.card ≤ x.tree.verts.card
  cut : r = .cut → E.live y = E.live x
  special : ∀ P, r = .special P → 16*y.tree.verts.card ≤ 15*x.tree.verts.card

theorem System.finish (s : E.System A b) (book : E.Book A b w u v r c es) :
    ∃ y d, E.Finish r v y d ∧ E.Normal y A b ∧ E.Exit b r v y := by
  obtain ⟨z,p,run,n,k⟩ := s.release book.endstate
  rcases book.finished with ⟨rfl,_⟩|⟨P,rfl,query⟩
  · exact ⟨_,_,.cut run,n,k.same,k.live.le,le_rfl,fun _ => k.live,by simp⟩
  · let q : Node t m X := ⟨v.tree,z⟩
    have l : (E.face q).chart.live = (E.face v).chart.live := k.live
    have query' : Query E.data q.tree (E.face q) P true none := by
      refine ⟨?_,k.stopped query.stopped,query.proper,query.long,?_⟩
      · rw [l]; exact query.ready
      · rw [l]; exact query.chosen
    obtain ⟨y,j,h,ok,f⟩ := s.individual n.toGood query'
    have neutral : E.Neutral b q y := by
      refine ⟨?_,f.same⟩
      funext i
      change ((E.face y).marks i).z = ((E.face q).marks i).z
      rw [f.marks]
    have drop : 16*y.tree.verts.card ≤ 15*v.tree.verts.card := f.drop
    exact ⟨y,_,.special run h,ok,k.same.trans neutral,f.live.trans k.live.le,
      by omega,by simp,fun _ _ => drop⟩

inductive Segment (E : Engine t m I K X) (A : Mat (Axes (Fin t) I) K) (b : I → ℤ) :
    Node t m X → Node t m X → Clock → Panel → Prop where
  | run {x base u v y r a c d q es}
      (start : E.Normal x A b) (pos : 0 < (E.live x).card)
      (enter : E.Opening x u a) (silent : E.Neutral b x base)
      (live : E.live u = E.live x) (same : u.tree = x.tree)
      (active : E.Active A b (E.window x) base u q)
      (fixed : q.rent = 0) (watch : q.up+q.down ≤ Fintype.card I)
      (book : E.Book A b (E.window x) u v r c es)
      (finish : E.Finish r v y d) (normal : E.Normal y A b) (exit : E.Exit b r v y) :
      Segment E A b x y (a+c+d) ⟨E.window x,es,q.add (bill es)⟩

theorem System.epoch (s : E.System A b) (n : E.Normal x A b) (pos : 0 < (E.live x).card) :
    ∃ y a p, E.Segment A b x y a p := by
  obtain ⟨base,u,a,q,go,neutral,live,tree,act,fix,note⟩ := s.opening n pos
  obtain ⟨v,r,c,es,book⟩ := s.loop act
  obtain ⟨y,d,run,ok,f⟩ := s.finish book
  exact ⟨_,_,_,.run n pos go neutral live tree act fix note book run ok f⟩

namespace Segment

variable (h : E.Segment A b x y a p)
include h

theorem epoch : E.Epoch x y a := by
  cases h with
  | run _ _ enter _ _ _ _ _ _ book finish => exact .go enter book.loop finish

theorem normal : E.Normal y A b := by cases h; assumption

theorem pos : 0 < (E.live x).card := by cases h; assumption

theorem live : E.live y ⊆ E.live x := by
  cases h with
  | run _ _ _ _ live _ _ _ _ book _ _ exit =>
    exact (exit.live.trans book.live).trans live.le

theorem size : y.tree.verts.card ≤ x.tree.verts.card := by
  cases h with
  | run _ _ _ _ _ same _ _ _ book _ _ exit =>
    rw [← same]
    exact exit.size.trans (card_le_card book.kept)

theorem drop :
    64*(E.live y).card ≤ 63*(E.live x).card ∨
    16*y.tree.verts.card ≤ 15*x.tree.verts.card ∨
    Zone.rank E.data.M (E.live y).card < Zone.rank E.data.M (E.live x).card := by
  have le := card_le_card h.live
  cases h with
  | run _ pos _ _ _ same act _ _ book _ _ exit =>
    rcases book.finished with ⟨e,cut⟩ | ⟨P,e,_⟩
    · rw [act.current.zone,← exit.cut e] at cut
      rcases Zone.exits pos le cut with a | a
      · exact Or.inl a
      · exact Or.inr (Or.inr a)
    · have bound := exit.special P e
      have := card_le_card book.kept
      rw [← same]
      exact Or.inr (Or.inl (by omega))

theorem periods {z : Snapshot (Fin t) I} {xs : List Bill}
    (tail : Snapshot.Periods (realization A) b (E.snap y) z xs) :
    Snapshot.Periods (realization A) b (E.snap x) z (p.charge::xs) := by
  cases h with
  | run _ _ _ silent _ _ active _ _ book _ _ exit =>
    obtain ⟨l,f,cur,part,spent,loss⟩ := book.before_last
    refine .boundary silent.marks silent.same ?_
    refine .close univ (active.part.trans book.events) active.fresh
      (active.part.trans part) ?_ active.valid.valid.certified
      cur.normal.valid.certified.realization ?_ ?_
      (.boundary exit.neutral.marks exit.neutral.same tail)
    · have h := cur.inside.1
      rw [active.initial] at h
      exact h
    · simp only [Bill.add_spent,card_univ]
      omega
    · simpa using loss

end Segment
end Engine
end FastLDMI.Numeric.Dispatch
