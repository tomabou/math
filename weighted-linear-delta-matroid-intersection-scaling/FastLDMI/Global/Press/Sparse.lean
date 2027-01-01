import FastLDMI.Global.Press.Retain

/-! # Counting all sparse reads, assignments, and source routing -/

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

theorem pair_le (D : Layout V U) (η : V → K) (δ : Bool) (x : U → K)
    (y : V → K) (r : K) (i : V) : (pairAt D η δ x y r i).time ≤ 52 := by
  cases δ <;> exact of_decide_eq_true rfl

theorem keep_le (D : Layout V U) (η : V → K) (δ : Bool) (x : U → K)
    (y : V → K) (r : K) (l : List V) :
    (keep D η δ x y r l).time ≤ 7+l.length*98 := by
  let q := records D η δ x y r l
  have a : q.time ≤ 3+l.length*(52+5+6) :=
    roll_le _ _ _ (pair_le D η δ x y r) (fun _ _ => le_rfl)
  have z : q.val.length = l.length := by
    clear a
    unfold q records
    rw [roll_val]
    induction l with
    | nil => rfl
    | cons i l ih => rw [List.foldr_cons,List.length_cons,← ih]; rfl
  have b : (roll q.val ref x update).time ≤ 3+q.val.length*(1+27+6) :=
    roll_le _ _ _ (fun _ => le_rfl) (fun _ _ => le_rfl)
  change q.time+1+(roll q.val ref x update).time ≤ _
  omega

include o in
theorem side_length : side s h ≤ m.special.length + 1 := by
  unfold side
  exact Nat.add_le_add_right ((Finset.card_le_card (show
    (univ.filter fun i => s.hub i ≠ h) ⊆ m.special.toFinset from
    fun i e => List.mem_toFinset.mpr (o.outside i (mem_filter.mp e).2))).trans
      (List.toFinset_card_le ..)) _

include o in
theorem core_le (D : Layout V U) (η : V → K) (δ : Bool) (x : U → K) :
    (core D k m η δ x).time ≤ (γ+150)*(1+(D.keys m).length) := by
  let y := x ∘ focus D δ
  let v := (m.up y).val.1
  have r := keep_le D η δ x v (v k) m.special
  have h := (o.explicit y).2.trans (Nat.mul_le_mul_left _ (side_length o))
  have z : (core D k m η δ x).time = 3+1+(2+(2+((m.up y).time+1+
      (2+1+(2+1+(3+1+(2+((keep D η δ x v (v k) m.special).time+1+(4+1+4))))))))) := by
    cases δ <;> rfl
  rw [z,D.length]
  nlinarith only [r,h,Nat.zero_le (γ*m.special.length),Nat.zero_le m.special.length]

include d o in
theorem core_key (b : ∀ r ∈ D.keys m, x r = y r) (r) (a : r ∈ D.keys m) :
    (core D k m η δ x).val.1 r = (core D k m η δ y).val.1 r := by
  simp only [core_val]
  obtain ⟨i,p,rfl|rfl⟩ := (D.in_keys m).mp a
  · rw [vector_live d p,vector_live d p,b _ (d.archived p),
      (direct (δ:=δ) d o i p b).1,(direct (δ:=δ) d o k o.blank b).1]
  rw [vector_archive d p,vector_archive d p,b _ (d.live_key.mpr p)]

end
end FastLDMI.Global.Press
