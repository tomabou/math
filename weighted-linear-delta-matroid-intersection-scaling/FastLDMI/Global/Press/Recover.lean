import FastLDMI.Global.Press.Effect

/-! # The stored program applies the projected physical transform and rolls it back -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Global.Press
open Finder Finder.Heavy Finder.Shadow Pulse Delivery
noncomputable section

variable {V U K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [DecidableEq K]
    {v : Axis V} {e : Axis U} {s : Slots V} {B : Matrix V V K}
    {m : Heavy.Machine V K} {u : Record V K} {q : V → ℤ} {a l : ℤ}
    {η f g : V → K} {k h p i j : V} {r : U} {γ n L : ℕ} {S : Finset ℕ}
    {δ : Bool} {x y : U → K} {w : Heavy.Band V K} {src : (V → K) → ℕ → K}
variable {D : Layout V U} (d : Placed D m) (o : Heavy.Core k p s f h u m src γ)
    (c : Heavy.Issued k s B f h q a u m γ)

include d o in
theorem forward :
    Feed.act (stage D k s q a l m η false) x (D.live i) =
    baseRow k p u f (x ∘ D.live) i - η i * baseRow k p u f (x ∘ D.live) k := by
  obtain ⟨r,z⟩ := (o.explicit (x ∘ D.live)).1
  change (∀ i ∈ m.special,
    (readout D m false x).1 i = baseRow k p u f (x ∘ D.live) i) at r
  by_cases g : i ∈ m.special
  · rw [special d g,if_neg (by decide),r i g,r k o.blank]
  have e : offset m (readout D m false x).2 i = offset m (src (x ∘ D.live)) i := by
    unfold offset
    congr 1
    apply List.map_congr_left
    exact fun w v => congrArg (w.coeff i * ·) (z w v)
  have n : i ≠ k := fun w => g (w ▸ o.blank)
  rw [shared d g]
  simp only [sign,Bool.false_eq_true,ite_false,adjustment,r k o.blank,e]
  rw [show baseRow k p u f (x ∘ D.live) i = u.vector i ⬝ᵥ (x ∘ D.live) by rw [baseRow,if_neg n],o.others i g]
  simp [sub_eq_add_neg,add_assoc]

include d o in
theorem projected (g : V → K) :
    let η := trim k m.price l (baseRow k p u f g)
    Feed.act (stage D k s q a l m η false) x (D.live i) =
      (jump k p m.price l u f g *ᵥ (x ∘ D.live)) i := by
  rw [jump_apply]; exact forward d o

include d o in
theorem same_offset (b : ∀ j ∈ m.special, y (D.archive j) = x (D.live j)) :
    adjustment m η k i (readout D m true y) = adjustment m η k i (readout D m false x) := by
  obtain ⟨p₁,s₁⟩ := (o.explicit (y ∘ D.archive)).1
  obtain ⟨p₂,s₂⟩ := (o.explicit (x ∘ D.live)).1
  obtain ⟨u,v⟩ := o.depends (x ∘ D.live) (y ∘ D.archive) b
  have g : (readout D m true y).1 k = (readout D m false x).1 k :=
    (p₁ k o.blank).trans ((u k o.blank).trans (p₂ k o.blank).symm)
  rw [adjustment,adjustment,g]
  apply congrArg (· - _)
  unfold offset
  congr 1
  exact List.map_congr_left fun w p =>
    congrArg (w.coeff i * ·) ((s₁ w p).trans ((v w p).trans (s₂ w p).symm))

include d o in
theorem inverse (empty : ∀ i ∈ m.special, x (D.archive i) = 0) :
    Feed.act (stage D k s q a l m η true) (Feed.act (stage D k s q a l m η false) x) = x := by
  let y := Feed.act (stage D k s q a l m η false) x
  have save : ∀ j ∈ m.special, y (D.archive j) = x (D.live j) :=
    fun j p => archive (k:=k) (s:=s) (q:=q) (a:=a) (l:=l) (δ:=false) (η:=η) d p
  ext r
  by_cases e : ∃ i, r = D.live i
  · obtain ⟨i,rfl⟩ := e
    change Feed.act _ y _ = _
    by_cases w : i ∈ m.special
    · rw [special d w,if_pos rfl,save i w]
    rw [shared d w,same_offset d o save]
    unfold y
    rw [shared d w]
    simp [sign]
  by_cases f : ∃ i ∈ m.special, r = D.archive i
  · obtain ⟨i,b,rfl⟩ := f
    rw [archive d b,if_pos rfl,empty _ b]
  push Not at e f
  rw [untouched e f,untouched e f]

end
end FastLDMI.Global.Press
