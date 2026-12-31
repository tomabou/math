import Rank2.Forest.Round

/-!
# End of the retry procedure
A receipt identifies the last scale. Either no enlargement took place
or the immediately preceding scale is paid for by distinct recorded
trees. The same bound applies to a last step that gains numerical rank.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Retry
open Internal Circuit Secant Component Run Code Charge
open scoped Classical

structure Receipt (m : ℕ) (H : Type) where
  last : ℕ
  deck : Deck m H
  changes : Finset H

variable {A : Wire} {m n s w d h U R k : ℕ} {J T K H : Type}
    [Field K] [DecidableEq K] {a : A K} {g : Gauge K}
    {x y : Fin m → K} {L : Capacity} {cost bill : ℕ → ℕ}
    {P : Palette m J T K} {E : Engine d m J}
    {q : Depot A m J T} {D : Deck m H} {F : Atlas m H} {c : J} {W : Support m}
    {z : Fin d → K} {l : List (Test (Key m J T))} {Z : Code A (Point d)}
    [Fintype H] [Online.Address H] [Fintype J] {r : Receipt m H}

structure Done (F : Atlas m H) (c : J) (g : Gauge K) (h : ℕ) (z : Fin d → K)
    (P : Palette m J T K) (x : Fin m → K) (W : Support m)
    (l : List (Test (Key m J T))) (s : ℕ) (D : Deck m H)
    (r : Receipt m H) (y : Fin m → K) : Prop where
  accepted : Accepted F c g h z P x W l r.last r.deck r.changes y
  ge : s ≤ r.last
  paid : (s = r.last ∧ D = r.deck) ∨ ∃ a, r.last = 4*a ∧ a ≤ r.deck.records.card

section
omit [DecidableEq K] [Fintype J]

theorem Done.last (hu : Done F c g h z P x W l s D r y) :
    LastRetry s r.last r.deck.records.card := hu.paid.imp_left And.left

theorem Done.upper (hu : Done F c g h z P x W l s D r y) (hv : Preserve F c P l) :
    r.last ≤ s + 4*m := by
  have hn := hu.last.le
  have hm : r.deck.records.card ≤ m :=
    (Finset.card_le_univ _).trans (hv.cover.bound.trans (count_le _))
  omega

theorem Done.back {D' : Deck m H} (hu : Done F c g h z P x W l (4*s) D' r y)
    (hr : s ≤ D'.records.card) : Done F c g h z P x W l s D r y := by
  refine ⟨hu.accepted,by have := hu.ge; omega,.inr ?_⟩
  rcases hu.paid with ⟨h₁,h₂⟩|he
  · exact ⟨s,h₁.symm,h₂ ▸ hr⟩
  · exact he

end

structure Setup (E : Engine d m J) (g : Gauge K) (h n U R : ℕ) (cost bill : ℕ → ℕ)
    (F : Atlas m H) (c : J) (P : Palette m J T K) (x : Fin m → K)
    (l : List (Test (Key m J T))) (Z : Code A (Point d)) (q : Depot A m J T)
    (a : A K) (z : Fin d → K) : Prop where
  point : Stage.Bounded g h x
  stable : Preserve F c P l
  levels : m ≤ 2^n
  old : weight l + 653*m ≤ U
  mono : Monotone bill
  supply : ∀ s, ∃ L, Rated E L ∧ Limits L h ∧ L.peak ≤ R ∧ U = L.length ∧
    Tariff m s L cost (bill s) ∧ Stock g L (n+2) q a P x cost ∧ Alphabet g L Z a z

theorem round_mono (n : ℕ) : Monotone (roundW n) := by
  intro u v huv
  unfold roundW growW
  gcongr

theorem Setup.trial (hd : 15 ≤ d)
    (he : Setup E g h n U R cost bill F c P x l Z q a z)
    (hu : Current F c g h z P x W l s D y) :
    Arrives g ((round hd F c E n U s (.seq .fst Z) (q.pull .fst) D l .snd).save
      (.fst : Code (Both A (Point m)) A)) (a,y)
      (fun o b => b.1 = a ∧ Answer F c g h z P x W l s D o b.2)
      (roundW n (bill s)) R := by
  obtain ⟨L,hE,hL,hR,hU,ht,hq,hz⟩ := he.supply s
  have hp : Cost g (.snd : Code (Both A (Point m)) _) (a,y) y 0 L.height :=
    Cost.snd a (fun i => (hu.offer.bounded i).trans
      (show h ≤ L.height by have := hL.room; have := hE.point_le; omega))
  have h' := round_ok hd hE hL ht (hq.before (D := Point m) y) hp
    (hz.before (D := Point m) y) he.point he.stable hu he.levels hU he.old
  exact (h'.weaken le_rfl hR).save ⟨rfl,le_rfl,le_rfl⟩

omit [DecidableEq K] [Fintype J] in
theorem round_stop {D' : Deck m H} (hv : Preserve F c P l) (hs : m < s) (hu : Answer F c g h z P x W l s D
    (.again D') y) : False := by
  have hb : D'.records.card ≤ m :=
    (Finset.card_le_univ _).trans (hv.cover.bound.trans (count_le _))
  exact (not_lt_of_ge (hu.2.trans hb)) hs

end Rank2.Forest.Retry
