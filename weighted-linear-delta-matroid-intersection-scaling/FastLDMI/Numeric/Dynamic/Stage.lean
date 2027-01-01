import FastLDMI.Numeric.Dynamic.Common

/-!
# Combining primitive charges in one numerical stage

The search uses two units, the size filter one, and the trial plus
move and normalization use four. Each unit is bounded in the scale of
the actual report, mark bill and accepted width.
-/

open Finset LDMI LDMI.Check

namespace FastLDMI.Numeric.Dynamic.Rules

open Scaling Machine Dispatch Dispatch.Engine

variable {t m fee u : ℕ} {I K X : Type} [Fintype I] [DecidableEq I] [Field K]
    {E : Engine t m I K X} {A : Mat (Axes (Fin t) I) K} {b : I → ℤ}
    {C : Cache t m X} {z : Zone} {x y : Node t m X} {a : Clock} {P : Mask m}
    (rules : Rules E A b C u fee)



private theorem shares (M u : ℕ) (z : Zone) (q j : Bill) (r : Report) (δ : ℕ) :
    stageWeight M u z ⟨q,r,0⟩ ≤ stageWeight M u z ⟨q.add j,r,δ⟩ ∧
    breadth M u z δ + (if z.high then 0 else j.up + j.down) ≤
      stageWeight M u z ⟨q.add j,r,δ⟩ := by
  cases hi : z.high with
  | true =>
    have h := stageWeight_least M u z ⟨q.add j,r,δ⟩
    simp only [stageWeight,breadth,hi,if_true,Nat.add_zero] at h ⊢
    exact ⟨le_rfl,h⟩
  | false =>
    have h : breadth M u z 0 ≤ breadth M u z δ := by
      cases cap : z.cap with
      | some L => simp [breadth,hi,cap]
      | none =>
        rw [breadth_small hi cap,breadth_small hi cap]
        exact Nat.mul_le_mul_left M (Nat.add_le_add_right (root_pos δ) _)
    simp only [below_eq hi,Bool.false_eq_true,if_false,Bill.add]
    omega

include rules

set_option maxHeartbeats 400000 in
theorem stage {w : Window} (s : E.System A b) (p : E.Current A b w x) (active : C.active w.zone x)
    (room : C.height x ≤ E.peak) :
    ∃ y route a e, E.Stage w x y route a ∧ E.Normal y A b ∧ E.Fact b w x y route e ∧
      (∀ P, route = Route.special P → C.picked y P) ∧ C.active w.zone y ∧ C.height y ≤ C.height x + expense E.data.M w.zone route ∧
      a.physical + C.reserve w.zone y ≤ C.reserve w.zone x +
        7*fee*stageWeight E.data.M u w.zone e := by
  have g := p.normal.toGood
  obtain ⟨v,c,q,r,work,n,h,on,b₀,k₀⟩ := rules.search s p.normal active room p.flags
  rw [Nat.mul_assoc 2] at k₀
  by_cases inside : w.zone.stay E.data.M w.initial (E.live v).card
  · by_cases retry : w.zone.high = false ∧ (E.live v).card < (E.live x).card
    · have f := s.fixed (route:=.again) g h (by simp [inside]) (by simp) (fun _ => retry)
      refine ⟨v,.again,_,_,.go (c:=Clock.fields 1 1 0) work ?_,n,f,by simp,on,by omega,?_⟩
      · rw [next_eq,if_pos inside,if_pos retry]
        exact .retry
      · simp only [Clock.add_physical,Clock.value,Clock.fields,Nat.add_zero,Nat.mul_assoc 7]
        omega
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
    obtain ⟨v₀,k,call,store,eq,light⟩ := s.logic.sizes n.stored n.valid (n.ready pos) stop
    let wv : Node t m X := ⟨v.tree,v₀⟩
    obtain ⟨choice,on₁,b₁,k₁⟩ := rules.sizes n on (b₀.trans room) pos stop call
    change C.height wv ≤ C.height v at b₁
    change k + C.reserve w.zone wv ≤ _ at k₁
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
      have choose : C.picked wv result.2 := choice result.2 (by rw [special] at sel; exact sel)
      refine ⟨wv,.special result.2,_,_,.go (c:=E.selectionClock wv k) work ?_,n',info,by rintro _ a; cases a; exact choose,on₁,by omega,?_⟩
      · rw [tag]
        exact .choose (.special call special)
      · have least := Nat.mul_le_mul_left fee
          (stageWeight_least E.data.M u w.zone ⟨q,r,0⟩)
        simp only [Clock.add_physical,selectionClock,Clock.value,Clock.fields,Clock.call,
          Nat.add_zero,Nat.mul_assoc 7]
        omega
    · have query : Query E.data wv.tree (E.face wv) result.2 false w.zone.cap :=
        ⟨rr,st,p.proper,by simp,_,_,ll,sel,(decide_eq_false special).symm⟩
      obtain ⟨y,a,j,δ,run,ok,note,on₂,b₂,k₂⟩ := rules.common s n' on₁ (by omega) h'.flags query p.unit
      have info := s.moved g h' note stay' (by rw [live,eq']; exact retry) p.unit
      refine ⟨y,.again,_,_,.go (c:=E.selectionClock wv k+a) work ?_,ok,info,by simp,on₂,by simp only [expense,if_true]; omega,?_⟩
      · rw [tag]
        exact .choose (.common call special run)
      · obtain ⟨l₀,l₁⟩ := shares E.data.M u w.zone q j r δ
        have h₀ := Nat.mul_le_mul_left fee l₀
        have h₁ := Nat.mul_le_mul_left fee l₁
        have least := Nat.mul_le_mul_left fee
          (stageWeight_least E.data.M u w.zone ⟨q.add j,r,δ⟩)
        rw [Nat.mul_assoc 4] at k₂
        simp only [Clock.add_physical,selectionClock,Clock.value,Clock.fields,Clock.call,
          Nat.add_zero,Nat.mul_assoc 7]
        omega
  · have f := s.fixed (route:=.cut) g h (by simp [inside]) (by simp) (by simp)
    refine ⟨v,.cut,_,_,.go (c:=Clock.fields 1 1 0) work ?_,n,f,by simp,on,by omega,?_⟩
    · rw [next_eq,if_neg inside]
      exact .cut
    · simp only [Clock.add_physical,Clock.value,Clock.fields,Nat.add_zero,Nat.mul_assoc 7]
      omega



end FastLDMI.Numeric.Dynamic.Rules
