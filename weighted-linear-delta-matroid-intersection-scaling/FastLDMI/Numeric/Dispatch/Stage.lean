import FastLDMI.Numeric.Dispatch.Fact

/-!
# Total correctness of one dispatch decision

The negative tight test needed for a price change is obtained from the
search outcome and counts. It is never invoked as a numerical primitive.
-/

open Finset LDMI LDMI.Check

namespace FastLDMI.Numeric.Dispatch.Engine

open Scaling Machine

variable {I K X : Type} [Fintype I] [DecidableEq I] [Field K] {t m : ℕ}
    {E : Engine t m I K X} {x v y : Node t m X} {A : Mat (Axes (Fin t) I) K}
    {b : I → ℤ} {w : Window}

structure Current (E : Engine t m I K X) (A : Mat (Axes (Fin t) I) K) (b : I → ℤ)
    (w : Window) (x : Node t m X) : Prop where
  normal : E.Normal x A b
  flags : E.flagged w.zone x
  zone : w.zone = Zone.make E.n E.data.M E.Q w.initial
  inside : w.zone.stay E.data.M w.initial (E.live x).card
  initial : (E.live x).card ≤ w.initial

theorem Current.unit (p : E.Current A b w x) (hi : w.zone.high = true) :
    w.zone.cap = some 1 := by
  rw [p.zone] at hi ⊢
  simp only [Zone.high,Zone.make,decide_eq_true_eq] at hi
  simp [Zone.cap,Zone.make,hi]

theorem Current.proper (p : E.Current A b w x) : Tree.Proper w.zone.cap := by
  rw [p.zone]
  exact Zone.proper _ _ _ _

theorem Current.pos (p : E.Current A b w x) : 0 < (E.live x).card := by
  have h := p.inside.2.1
  rw [p.zone] at h
  exact (Zone.floor_pos _).trans_le h

theorem Current.next {e : Event} (p : E.Current A b w x) (n : E.Normal y A b)
    (q : E.Fact b w x y .again e) : E.Current A b w y :=
  ⟨n,q.flags,p.zone,Classical.byContradiction (fun h => by cases q.exit.mpr h),
    (card_le_card q.live).trans p.initial⟩

theorem Normal.rewrite (p : E.Normal v A b)
    (tree : y.tree = v.tree) (eq : E.face y = E.face v) (ok : E.views.ok y.tree y.raw) :
    E.Normal y A b := by
  refine ⟨⟨ok,?_⟩,?_,?_⟩
  · rw [tree,eq]; exact p.valid
  · rw [tree]; exact p.positive
  · rw [tree,live,eq]; exact p.reduced

theorem System.stage (s : E.System A b) (p : E.Current A b w x) :
    ∃ y route a e, E.Stage w x y route a ∧ E.Normal y A b ∧ E.Fact b w x y route e := by
  have g := p.normal.toGood
  obtain ⟨v,c,q,r,search,n,h⟩ := s.search g p.flags
  by_cases inside : w.zone.stay E.data.M w.initial (E.live v).card
  · by_cases retry : w.zone.high = false ∧ (E.live v).card < (E.live x).card
    · have f := s.fixed (route:=.again) g h (by simp [inside]) (by simp) (fun _ => retry)
      refine ⟨v,.again,_,_,.go (c:=Clock.fields 1 1 0) search ?_,n,f⟩
      rw [next_eq,if_pos inside,if_pos retry]
      exact .retry
    have stop : (E.face v).chart.stopped := by
      apply h.stopped
      cases hi : w.zone.high with
      | true => exact Or.inl rfl
      | false =>
        exact Or.inr (le_antisymm (card_le_card h.live)
          (Nat.le_of_not_lt (fun k => retry ⟨hi,k⟩)))
    have pos : 0 < (E.live v).card := by
      have a := inside.2.1
      rw [p.zone] at a
      exact (Zone.floor_pos _).trans_le a
    obtain ⟨u,k,call,store,eq,light⟩ := s.logic.sizes n.stored n.valid (n.ready pos) stop
    let wv : Node t m X := ⟨v.tree,u⟩
    have eq' : E.face wv = E.face v := eq
    have n' : E.Normal wv A b := n.rewrite rfl eq' store
    have h' : E.Receipt b w.zone x wv q r := h.rewrite rfl eq'
    have stay' : w.zone.stay E.data.M w.initial (E.live wv).card := by
      rw [live,eq']; exact inside
    have rr : wv.tree.Ready (E.live wv) := n'.ready (by rw [live,eq']; exact pos)
    have ll : wv.tree.Light (E.live wv) E.data.M (E.views.size wv.raw) := by
      rw [live,eq']; exact light
    have st : (E.face wv).chart.stopped := by rw [eq']; exact stop
    have tag : (E.next w x v).out = .choose := by
      rw [next_eq,if_pos inside,if_neg retry]
    let result := (E.select wv).out
    have sel : wv.tree.Selection (E.live wv) E.data.M (E.views.size wv.raw)
        result.1 result.2 := rr.select ll
    by_cases special : result.1 = .individual
    · have query : Query E.data wv.tree (E.face wv) result.2 true none :=
        ⟨rr,st,by simp [Tree.Proper],fun _ => rfl,_,_,ll,sel,(decide_eq_true special).symm⟩
      have info := s.fixed (route:=.special result.2) g h' (by simp [stay'])
        (by rintro _ eq; cases eq; exact query) (by simp)
      refine ⟨wv,.special result.2,_,_,.go (c:=E.selectionClock wv k) search ?_,n',info⟩
      rw [tag]
      exact .choose (.special call special)
    · have query : Query E.data wv.tree (E.face wv) result.2 false w.zone.cap :=
        ⟨rr,st,p.proper,by simp,_,_,ll,sel,(decide_eq_false special).symm⟩
      obtain ⟨y,a,j,δ,run,ok,note⟩ := s.common n'.toGood h'.flags query p.unit
      have info := s.moved g h' note stay' (by rw [live,eq']; exact retry) p.unit
      refine ⟨y,.again,_,_,.go (c:=E.selectionClock wv k+a) search ?_,ok,info⟩
      rw [tag]
      exact .choose (.common call special run)
  · have f := s.fixed (route:=.cut) g h (by simp [inside]) (by simp) (by simp)
    refine ⟨v,.cut,_,_,.go (c:=Clock.fields 1 1 0) search ?_,n,f⟩
    rw [next_eq,if_neg inside]
    exact .cut

end FastLDMI.Numeric.Dispatch.Engine
