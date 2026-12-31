import Rank2.Large.Repro
import Rank2.Large.Order
import Rank2.Large.CountTrial

/-! Choice of all numerical components of a trial on the fine scale.
Subroutines depend on dimensions only. -/
set_option autoImplicit false
set_option exponentiation.threshold 10000
noncomputable section
namespace Rank2.Large.Trial
open Matrix Module Run Code Scheme Polynomial

variable {d m r G : ℕ} {I J C : Type} [Fintype I] [Online.Address I] [Online.Numbered I] [Fintype J] [Online.Address J] [Fintype C] [Online.Address C]
  {R Z : ℕ[X]}

structure Hardware (d m r G : ℕ) (R Z : ℕ[X]) where
  large : 2000 ≤ r
  length : width m ≤ r^3200
  thin : Online.Ordinal.Thin r
  square : Online.Ordinal.Square r
  eliminate : Online.Ordinal.Eliminate r G
  time : ℕ
  limit : time ≤ r
  tester : Tester d m time R
  merge : Contact.Aligner d (r^33) (r^5578) Z
  reach : Reach.Structure

structure Layout (m r : ℕ) (I J C : Type) [Fintype I] [Fintype J] [Fintype C] : Prop where
  rows : Fintype.card I ≤ 4*width m
  cols : Fintype.card J ≤ 4*width m
  colour : 0 < Fintype.card C
  colours : Fintype.card C ≤ 3*r^16

abbrev Circuit (d m r : ℕ) (I J C : Type) [Fintype I] [Fintype J] [Fintype C] :=
  Program d m (r^1592) (r^16) (r^321) I J C (Keys.Short r) (Fin (r^739))

namespace Hardware
variable (u : Hardware d m r G R Z)

include u

theorem one : 1 ≤ r := le_trans (by decide : 1 ≤ 2000) u.large
theorem enough : 13 ≤ r := le_trans (by decide : 13 ≤ 2000) u.large

theorem size : m ≤ r^3200 := (Nat.le_add_left _ _).trans u.length
theorem slots : Fintype.card (Line m) ≤ r^3201 := by
  rw [line_size,Nat.mul_comm]
  exact ((Mono.one u.size).scale 2).shift ((show 2 ≤ 2000 by decide).trans u.large)

theorem terminal {n : ℕ} (h : n ≤ 4*width m) : n ≤ r^3201 :=
  (((Mono.one u.length).scale 4).from_le h).shift ((show 4 ≤ 2000 by decide).trans u.large)

omit [Online.Address I] [Online.Numbered I] in
theorem allData (h : Fintype.card I ≤ 4*width m) :
    Fintype.card (AddrSet (Line m) I) ≤ r^3201 := by
  have hi : Mono r (Fintype.card I) 4 3200 := ((Mono.one u.length).scale 4).from_le h
  rw [Fintype.card_sum,Fintype.card_sum,line_size]
  have ht := (Mono.one u.size).times 2
  exact (ht.add (hi.add ht)).shift ((show 2+(4+2) ≤ 2000 by decide).trans u.large)

omit [Online.Address C] in
theorem compactSize (h : Fintype.card C ≤ 3*r^16) : Fintype.card C*2 ≤ r^17 :=
  ((show Mono r _ 3 16 from h).times 2).shift ((show 2*3 ≤ 2000 by decide).trans u.large)

theorem room {a : ℕ} (h : a ≤ 3*r^16) :
    r^2461*a*2 + r^2432*(r^16*a)*2 + (r^2432*(r^16*a)*2 + r^2461*a*2) ≤ r^2478 := by
  have ha : Mono r a 3 16 := h
  have hi := ((Mono.power r 2461).mul ha).times 2
  have hw := ((Mono.power r 2432).mul ((Mono.power r 16).mul ha)).times 2
  exact ((hi.sum hw u.one).add (hw.sum hi u.one)).shift
    ((show 24 ≤ 2000 by decide).trans u.large)

theorem price {a : ℕ} (h : a ≤ 3*r^16) : Deck.price (r^2478) (a*2) 4 ≤ r^5578 := by
  have ha : Mono r a 3 16 := h
  have hn := Mono.power r 2478
  have h₁ : Mono r (Deck.price (r^2478) (a*2) 4) 65 4972 :=
    hn.mul ((hn.mul (((ha.times 2).times 10).sum (Mono.const r 3) u.one)).sum (Mono.const r 2) u.one)
  exact (h₁.shift ((show 65 ≤ 2000 by decide).trans u.large)).trans
    (Nat.pow_le_pow_right u.one (by decide))

theorem mergeSize {a : ℕ} (h : a ≤ 3*r^16) : r^16*a*2 ≤ r^33 :=
  (((Mono.power r 16).mul (show Mono r _ 3 16 from h)).times 2).shift
    ((show 6 ≤ 2000 by decide).trans u.large)

def chunks (h : Fintype.card I ≤ 4*width m) : I ↪ Fin (r^321) × Keys.Short r :=
  let e : Fin (r^321) × Keys.Short r ≃ Fin (r^321*(r^2560*r^320)) :=
    (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv
  let f : Fin (Fintype.card I) ↪ Fin (r^321*(r^2560*r^320)) :=
    ⟨fun i => ⟨i.val, i.isLt.trans_le (by rw [← pow_add,← pow_add]; exact u.terminal h)⟩,
      fun _ _ h => Fin.ext (congrArg (Fin.val : Fin (r^321*(r^2560*r^320)) → ℕ) h)⟩
  (Online.Numbered.ordinal I).toEmbedding.trans (f.trans e.symm.toEmbedding)

def batches : Batches m (Fin (r^739)) (r^2461) :=
  Batches.consecutive (pow_pos u.one _) (by rw [← pow_add]; exact u.size)

theorem product {E F : Type} [Fintype E] [Fintype F] [Online.Address E] [Online.Address F]
    (he : Fintype.card E ≤ r^3201) (hf : Fintype.card F ≤ r^3201) :
    MM.Valid (Online.Ordinal.product Online.Ordinal.short (r^3201) E F (Fin (r^1592))) (r^6404) (r^3202) :=
  u.thin 3201 1592 (by decide) (by decide) E F (Fin (r^1592)) he hf (Fintype.card_fin _).le

end Hardware
end Rank2.Large.Trial
