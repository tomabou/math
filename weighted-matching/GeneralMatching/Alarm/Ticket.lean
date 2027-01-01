import GeneralMatching.Alarm.Card

/-! 各根に対して必要な予約は一つ。価格と補正は表から直接得る。 -/
namespace GM.Alarm
open Finset WM Search Owner GM.Priority
noncomputable section

def fromBid (c : Card) (o : Option Bid) : Option Notice :=
  o.elim none (fun w => some (w.1-c.2.2,.inr w.2))

def ticket (i : ℕ) (c : Card) (k : ℕ) (o : Option Bid) : Option Notice :=
  c.1.elim none fun p =>
    if p.1.isSome then
      if p.2.isSome then (if decide (2 ≤ k) then some (c.2.1,.inl i) else none)
      else fromBid c o
    else none

def quote (n : ℕ) (tags : Tags) (h : Cards) (b : Sheet) (i : ℕ) :=
  let t := sizeAt n tags i
  ticket i (read n h i) t.1 (low n b t.2)

variable {F H : Tree} {G : Network} {K : Cycles} {s s' : Paint} {τ δ : ℝ}
  {y a g y' a' g' : ℕ → ℝ} {i j k z v u w n e d : ℕ} {S T : Nodes}
variable {f f' : Priority.Values} {q m q' m' : Diary} {x : Notice} {b : Sheet} {t : Atlas}
  {r : ℕ → ℕ} {o : Option Notice} {l : List ℕ} {c : Bid}
variable {h h' : Cards} {r' : ℕ → ℕ} {tags : Tags}

theorem internal_iff (idx : Heavy F r) (hi : i ∈ F.I) : 2 ≤ (F.D i).card ↔ i ∈ F.branch := by
  constructor
  · intro le; apply Tree.mem_branch.mpr; refine ⟨hi,fun no => ?_⟩
    rw [Tree.leaf_set no,card_singleton] at le; omega
  intro hb
  obtain ⟨j,hj,_⟩ := idx.trunk _ hb
  exact one_lt_card.mpr ⟨j,Tree.child_in hi hj,i,F.self i hi,Tree.child_ne hi hj⟩

theorem fromBid_mem {p : Card} {w : Option Bid} (eq : fromBid p w = some x) :
    ∃ c, w = some c ∧ x = (c.1-p.2.2,.inr c.2) := by
  cases w with
  | none => contradiction
  | some c => exact ⟨c,rfl,(Option.some.inj eq).symm⟩

structure Prepared (n : ℕ) (F : Tree) (s : Paint) (y : ℕ → ℝ) (τ : ℝ) (g : ℕ → ℝ)
    (r : ℕ → ℕ) (t : Atlas) (tags : Tags) (h : Cards) : Prop where
  sm : Peel.Short n F.I
  stamp : Stamped n F r t
  tag : Tagged n F r tags
  card : Aligned n F s y τ g h

namespace Prepared
variable (p : Prepared n F s y τ g r t tags h) (data : Sync n F.leaves (pin n t) f b)
include p

theorem outer (hi : i ∈ F.R) (o : Outer s i) :
    quote n tags h b i = none := by
  simp [quote,ticket,p.card.root hi,show (s i).1 = none from o]

theorem inner (hi : i ∈ F.R) (o : Inner s i) :
    quote n tags h b i = if i ∈ F.branch then some (expire y τ i) else none := by
  have eq : y i - stride s τ i = τ+y i := by rw [o.down,sub_neg_eq_add,add_comm]
  simp only [quote,ticket,p.card.root hi,sizeAt,RealizesAt.lookup p.tag (F.roots hi),Owner.tag,
    Option.elim,o.1,o.2,if_true,eq,decide_eq_true_eq,expire,
    internal_iff (Index.toHeavy p.stamp) (F.roots hi)]

theorem waiting (hi : i ∈ F.R) (o : Far s i) :
    quote n tags h b i = fromBid (read n h i) (low n b (r i)) := by
  simp [quote,ticket,p.card.root hi,sizeAt,RealizesAt.lookup p.tag (F.roots hi),Owner.tag,o.1,o.2]

theorem inactive (hi : i < 2^n) (no : i ∉ F.R) :
    quote n tags h b i = none := by simp [quote,ticket,p.card.absent hi no]

include data
theorem correct (hi : i < 2^n) :
    Least (Request F s y τ g f i) (quote n tags h b i) := by
  constructor
  · intro x eq
    by_cases hr : i ∈ F.R
    · rcases modes s i with o|o|o
      · rw [p.outer hr o] at eq; contradiction
      · rw [p.inner hr o] at eq
        split at eq
        · rw [←Option.some.inj eq]; exact .openAt hr (by assumption) o
        contradiction
      · rw [p.waiting hr o] at eq
        obtain ⟨c,hc,rfl⟩ := fromBid_mem eq
        obtain ⟨u,hu,v,w⟩ := data.source p.stamp hr hc
        rw [p.card.root hr]; exact .reach hr o hu v w
    rw [p.inactive hi hr] at eq; contradiction
  · intro x req
    cases req with
    | openAt hr hb o =>
      rw [p.inner hr o,if_pos hb]; exact ⟨_,rfl,le_rfl⟩
    | @reach u c hr o hu top v =>
      obtain ⟨d,w,le⟩ := data.dominates p.stamp p.sm hu (τ:=c.1) ⟨c,v,le_rfl⟩
      rw [top] at w
      rw [p.waiting hr o,fromBid,w,p.card.root hr]
      exact ⟨_,rfl,sub_le_sub le le_rfl⟩

end Prepared
end
end GM.Alarm

