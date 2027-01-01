import FastLDMI.Numeric.Dispatch.Loop

/-!
# Opening and closing the observation interval

Only the upper range observes all pair memberships initially. A release
opens any remaining cache at the old fees. Rule 3 first releases, then
uses the individual increments and an unmarked maximum consumption.
-/

open Finset LDMI LDMI.Check

namespace FastLDMI.Numeric.Dispatch.Engine

open Scaling Machine

variable {I K X : Type} {t m : ℕ} (E : Engine t m I K X)

def header (x : Node t m X) (p : ℕ) : Clock :=
  Clock.value (E.count x) + Clock.value (E.classify (E.count x).out) +
    Clock.fields 6 8 1 + Clock.call (.reset : Cmd t m) p

inductive Opening : Node t m X → Node t m X → Clock → Prop where
  | plain {x u p}
      (low : (E.window x).zone.high = false)
      (reset : E.call x .reset u p) :
      Opening x ⟨x.tree,u⟩ (E.header x p)
  | marked {x u p v q}
      (high : (E.window x).zone.high = true)
      (reset : E.call x .reset u p)
      (watch : E.call ⟨x.tree,u⟩ .watch v q) :
      Opening x ⟨x.tree,v⟩ (E.header x p + Clock.call (.watch : Cmd t m) q)

def closing (p : ℕ) : Clock := Clock.call (.release : Cmd t m) p + Clock.fields 1 1 1

inductive Finish : Route m → Node t m X → Node t m X → Clock → Prop where
  | cut {x v p} (release : E.call x .release v p) :
      Finish .cut x ⟨x.tree,v⟩ (closing (t:=t) (m:=m) p)
  | special {x v p P y a} (release : E.call x .release v p)
      (individual : E.Individual P ⟨x.tree,v⟩ y a) :
      Finish (.special P) x y (closing (t:=t) (m:=m) p + a)

variable {E} {x y v u : Node t m X} {r : Route m} {a c : Clock}

theorem Opening.unique (det : Deterministic E.op)
    (p : E.Opening x y a) (q : E.Opening x u c) : y = u ∧ a = c := by
  cases p with
  | plain low h =>
    cases q with
    | plain _ k =>
      obtain ⟨rfl,rfl⟩ := E.functional _ det h k
      exact ⟨rfl,rfl⟩
    | marked high => simp [low] at high
  | marked high h l =>
    cases q with
    | plain low => simp [low] at high
    | marked _ k j =>
      obtain ⟨rfl,rfl⟩ := E.functional _ det h k
      obtain ⟨rfl,rfl⟩ := E.functional _ det l j
      exact ⟨rfl,rfl⟩

theorem Finish.unique (det : Deterministic E.op)
    (p : E.Finish r x y a) (q : E.Finish r x u c) : y = u ∧ a = c := by
  cases p with
  | cut h =>
    cases q with
    | cut k =>
      obtain ⟨rfl,rfl⟩ := E.functional _ det h k
      exact ⟨rfl,rfl⟩
  | special h l =>
    cases q with
    | special k j =>
      obtain ⟨rfl,rfl⟩ := E.functional _ det h k
      obtain ⟨rfl,rfl⟩ := l.unique det j
      exact ⟨rfl,rfl⟩

variable [Fintype I] [DecidableEq I] [Field K]
    {A : Mat (Axes (Fin t) I) K} {b : I → ℤ}

structure Neutral (E : Engine t m I K X) (b : I → ℤ) (x y : Node t m X) : Prop where
  marks : (E.snap y).z = (E.snap x).z
  same : (E.snap y).potential b = (E.snap x).potential b

omit [Fintype I] [DecidableEq I] [Field K] in
theorem Neutral.trans (p : E.Neutral b x v) (q : E.Neutral b v y) : E.Neutral b x y :=
  ⟨q.marks.trans p.marks,q.same.trans p.same⟩

theorem System.inside (s : E.System A b) (x : Node t m X) (h : 0 < (E.live x).card) :
    (E.window x).zone.stay E.data.M (E.window x).initial (E.live x).card := by
  rw [E.window_eq x s.terms]
  refine ⟨by dsimp; omega,Zone.floor_le h,?_⟩
  simp only [Zone.make,Zone.high,decide_eq_false_iff_not]
  omega

theorem System.opening (s : E.System A b) (n : E.Normal x A b) (h : 0 < (E.live x).card) :
    ∃ base u a q, E.Opening x u a ∧ E.Neutral b x base ∧ E.live u = E.live x ∧
      u.tree = x.tree ∧ E.Active A b (E.window x) base u q ∧ q.rent = 0 ∧
      q.up + q.down ≤ Fintype.card I := by
  obtain ⟨v,p,go,k,e⟩ := s.logic.reset n.stored n.valid
  let base : Node t m X := ⟨x.tree,v⟩
  have eq : E.face base = (E.face x).reset := e
  have live : E.live base = E.live x := by rw [Engine.live,eq]; rfl
  have ok : E.Normal base A b := by
    refine ⟨⟨k,?_⟩,n.positive,?_⟩
    · rw [eq]; exact n.valid.reset
    · rw [live]; exact n.reduced
  have neutral : E.Neutral b x base := by
    constructor <;> rw [snap,snap,eq] <;> rfl
  have fresh : ∀ i, ((E.face base).marks i).seen = none := by rw [eq]; intro i; rfl
  have zone : (E.window x).zone = Zone.make E.n E.data.M E.Q (E.window x).initial := by
    rw [E.window_eq x s.terms]
  have init : (E.window x).initial = (E.live base).card := by rw [live]; rfl
  cases high : (E.window x).zone.high with
  | false =>
    have cur : E.Current A b (E.window x) base :=
      ⟨ok,by simp [flagged,high],zone,live.symm ▸ s.inside x h,init.ge⟩
    exact ⟨base,base,_,_,.plain high go,neutral,live,rfl,
      ⟨ok.toGood,fresh,init,cur,.empty _⟩,rfl,Nat.zero_le _⟩
  | true =>
    obtain ⟨u,j,watch,k',out⟩ := s.logic.watch ok.stored ok.valid fresh
    let y : Node t m X := ⟨x.tree,u⟩
    have ff : E.face y = (E.face base).watch univ := out
    have ly : E.live y = E.live x := by rw [Engine.live,ff]; exact live
    have ny : E.Normal y A b := by
      refine ⟨⟨k',?_⟩,n.positive,?_⟩
      · rw [ff]; exact ok.valid.watch _
      · rw [ly]; exact n.reduced
    have flags : E.flagged (E.window x).zone y := by
      rw [flagged,ff]
      exact fun _ => Face.watch_seen _
    have cur : E.Current A b (E.window x) y :=
      ⟨ny,flags,zone,by rw [ly]; exact s.inside x h,by rw [ly]; exact le_rfl⟩
    obtain ⟨q,part,fix,bill⟩ := (E.face base).watch_bill x.tree b univ
    refine ⟨base,y,_,q,.marked high go watch,neutral,ly,rfl,
      ⟨ok.toGood,fresh,init,cur,?_⟩,fix,bill.le.trans (card_le_univ _)⟩
    rw [snap,snap,ff]
    exact part

structure Released (E : Engine t m I K X) (b : I → ℤ) (x y : Node t m X) : Prop where
  same : E.Neutral b x y
  live : E.live y = E.live x
  stopped : (E.face x).chart.stopped → (E.face y).chart.stopped

theorem System.release (s : E.System A b) (n : E.Normal x A b) :
    ∃ v p, E.call x .release v p ∧ E.Normal ⟨x.tree,v⟩ A b ∧
      E.Released b x ⟨x.tree,v⟩ := by
  obtain ⟨v,p,run,k,op⟩ := s.logic.release n.stored n.valid
  obtain ⟨val,live,stop⟩ := n.valid.open_cache op
  have reduced : x.tree.Reduced (E.views.face v).chart.live := by
    rw [live]; exact n.reduced
  obtain ⟨q,iv,rent,zero⟩ := n.valid.open_bill op
  refine ⟨v,p,run,⟨⟨k,val⟩,n.positive,reduced⟩,⟨?_,?_⟩,live,stop⟩
  · change ((E.views.face v).snap x.tree).z = _
    rcases op with h|⟨M,d,u,_,e,h⟩
    · rw [h]; rfl
    · rw [h,e rfl,Face.watch_empty]; rfl
  · rcases op with h|⟨M,d,u,step,e,h⟩
    · change ((E.views.face v).snap x.tree).potential b = _
      rw [h]; rfl
    · change ((E.views.face v).snap x.tree).potential b = _
      rw [h,e rfl,Face.watch_empty]
      simpa [Bill.zero] using (n.valid.pivot_bill step).potential_eq

end FastLDMI.Numeric.Dispatch.Engine
