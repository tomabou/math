import FastLDMI.Global.Press.Valid

/-! # Pointwise value of every installed correction -/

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

variable {z : Signal V K}

def adjustment (m : Heavy.Machine V K) (η : V → K) (k : V) (i : V)
    (z : Signal V K) :=
  offset m z.2 i - η i * z.1 k

include d in
theorem sources (b : List (Heavy.Band V K)) :
    ((b.map (extend D δ)).map fun g => shifted (z.1 k) z.2 g.key * g.coeff (D.live i)).sum =
    sign δ ((b.map fun g => g.coeff i * z.2 g.key).sum) := by
  induction b with
  | nil => simp [sign]
  | cons w b ih =>
    rw [List.map_cons,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,ih]
    cases δ <;> simp only [extend,d.left i,shifted,sign,ite_true,Bool.false_eq_true,
      ite_false] <;> ring

include d in
theorem total :
    ((extra D a l η δ :: m.bands.map (extend D δ)).map
      fun g => shifted (z.1 k) z.2 g.key * g.coeff (D.live i)).sum =
    sign δ (adjustment m η k i z) := by
  rw [List.map_cons,List.sum_cons,sources d]
  cases δ <;> simp only [extra,adjustment,d.left i,shifted,sign,offset,ite_true,
    Bool.false_eq_true,ite_false] <;> ring

include d in
theorem shared (b : i ∉ m.special) :
    Feed.act (stage D k s q a l m η δ) x (D.live i) =
    x (D.live i) + sign δ (adjustment m η k i (readout D m δ x)) := by
  have c := mt d.live_key.mp b
  simp only [Feed.act,stage,if_neg c,if_pos (d.live i),core_val,total d]

include d in
theorem special (b : i ∈ m.special) :
    Feed.act (stage D k s q a l m η δ) x (D.live i) =
    if δ then x (D.archive i)
    else (readout D m δ x).1 i - η i * (readout D m δ x).1 k := by
  simp only [Feed.act,stage,if_pos (d.live_key.mpr b),core_val,vector_live d b]

include d in
theorem archive (b : i ∈ m.special) :
    Feed.act (stage D k s q a l m η δ) x (D.archive i) =
    if δ then 0 else x (D.live i) := by
  simp only [Feed.act,stage,if_pos (d.archived b),core_val,vector_archive d b]

theorem untouched (u : ∀ i, r ≠ D.live i) (b : ∀ i ∈ m.special, r ≠ D.archive i) :
    Feed.act (stage D k s q a l m η δ) x r = x r := by
  have w : r ∉ D.keys m := by
    rw [Layout.in_keys]
    rintro ⟨i,p,h|h⟩
    · exact u i h
    exact b i p h
  have c : r ∉ D.liveSet := fun h => u _ (mem_filter.mp h).2.symm
  simp only [Feed.act,stage,if_neg w,if_neg c]

end
end FastLDMI.Global.Press
