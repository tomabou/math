import FastLDMI.Global.Legal.Special

/-! # The opening pays for resetting the cache and any initial observation -/

open Finset LDMI LDMI.Check
namespace FastLDMI.Numeric.Dispatch.Engine

open Scaling Machine Numeric.Dynamic
noncomputable section

variable {t m fee u : ℕ} {I K X : Type} [Fintype I] [DecidableEq I] [Field K]
    {E : Engine t m I K X} {A : Mat (Axes (Fin t) I) K} {b : I → ℤ}
    {C : Dynamic.Cache t m X} {z : Zone} {w : Window}
    {x x₀ base y v : Node t m X} {a c : Clock} {P : Mask m}
    {e : Event} {es : List Event} {p : Panel} {ps : List Panel}
    {q j : Bill} {r : Route m} {δ f α : ℕ}

variable (s : E.Dimensions) (ops : E.Access A b C u fee)

theorem Dimensions.inside (s : E.Dimensions) (x : Node t m X) (h : 0 < (E.live x).card) :
    (E.window x).zone.stay E.data.M (E.window x).initial (E.live x).card := by
  rw [E.window_eq x s.terms]
  refine ⟨by dsimp; omega,Zone.floor_le h,?_⟩
  simp only [Zone.make,Zone.high,decide_eq_false_iff_not]
  omega

include s ops

theorem Access.opening (n : E.Normal x A b) (h : 0 < (E.live x).card)
    (fresh : C.clear x) (room : C.height x ≤ E.peak) :
    ∃ base u a q, E.Opening x u a ∧ E.Neutral b x base ∧ E.live u = E.live x ∧
      u.tree = x.tree ∧ E.Active A b (E.window x) base u q ∧ q.rent = 0 ∧
      q.up + q.down ≤ Fintype.card I ∧
      C.active (E.window x).zone u ∧ C.height u ≤ C.height x ∧
      a.physical + C.reserve (E.window x).zone u ≤ 2*fee*E.n := by
  obtain ⟨v,p,go,k,e,on,h₀,k₀⟩ := ops.reset n fresh room h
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
    refine ⟨base,base,_,_,.plain high go,neutral,live,rfl,
      ⟨ok.toGood,fresh,init,cur,.empty _⟩,rfl,Nat.zero_le _,on,h₀,?_⟩
    simp only [header,Clock.add_physical,Clock.value,Clock.fields,Clock.call,Nat.zero_add,
      Nat.mul_assoc 2]
    unfold base
    omega
  | true =>
    have enough : 128*E.data.M < (E.live base).card := by
      rw [live]
      exact (s.inside x h).2.2.resolve_left (by simp [high])
    obtain ⟨u,j,watch,k',out,on',h₁,k₁⟩ := ops.watch ok on (h₀.trans room) high enough fresh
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
      ⟨ok.toGood,fresh,init,cur,?_⟩,fix,bill.le.trans (card_le_univ _),on',h₁.trans h₀,?_⟩
    · rw [snap,snap,ff]; exact part
    simp only [header,Clock.add_physical,Clock.value,Clock.fields,Clock.call,Nat.zero_add,
      Nat.mul_assoc 2]
    dsimp only [base,y] at k₁ ⊢
    omega
end
end FastLDMI.Numeric.Dispatch.Engine
