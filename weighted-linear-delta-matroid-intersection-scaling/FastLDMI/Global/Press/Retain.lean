import FastLDMI.Global.Press.Core

/-! # Values of the restored key rows -/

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

theorem keep_cons (D : Layout V U) (η : V → K) (δ : Bool) (x : U → K)
    (y : V → K) (r : K) (i : V) (l : List V) :
    (keep D η δ x y r (i::l)).val =
    Function.update
      (Function.update (keep D η δ x y r l).val (D.archive i)
        (if δ then 0 else x (D.live i)))
      (D.live i) (if δ then x (D.archive i) else y i - η i*r) := by
  cases δ <;> rfl

include d in
theorem key_live (η : V → K) (δ : Bool) (x : U → K)
    (y : V → K) (r : K) {l : List V} (a : ∀ t ∈ l, t ∈ m.special) (b : i ∈ l) :
    (keep D η δ x y r l).val (D.live i) =
      if δ then x (D.archive i) else y i - η i*r := by
  induction l with
  | nil => cases b
  | cons t l ih =>
    rw [keep_cons]
    by_cases h : i = t
    · rw [h,Function.update_self]
    rw [Function.update_of_ne (d.left.injective.ne h),
      Function.update_of_ne (Ne.symm (d.disjoint t (a _ List.mem_cons_self) i))]
    exact ih (fun j u => a _ (List.mem_cons_of_mem _ u)) ((List.mem_cons.mp b).resolve_left h)

include d in
theorem key_archive (η : V → K) (δ : Bool) (x : U → K)
    (y : V → K) (r : K) {l : List V} (a : ∀ t ∈ l, t ∈ m.special) (b : i ∈ l) :
    (keep D η δ x y r l).val (D.archive i) = if δ then 0 else x (D.live i) := by
  induction l with
  | nil => cases b
  | cons t l ih =>
    rw [keep_cons,Function.update_of_ne (d.disjoint i (a i b) t)]
    by_cases h : i = t
    · rw [h,Function.update_self]
    rw [Function.update_of_ne (mt (d.unique i (a i b) t (a _ List.mem_cons_self)) h)]
    exact ih (fun j u => a _ (List.mem_cons_of_mem _ u)) ((List.mem_cons.mp b).resolve_left h)

include d in
theorem vector_live (b : i ∈ m.special) :
    vectorAt D k m η δ x (D.live i) =
    if δ then x (D.archive i) else (readout D m δ x).1 i - η i*(readout D m δ x).1 k :=
  key_live d η δ x _ _ (fun i p => p) b

include d in
theorem vector_archive (b : i ∈ m.special) :
    vectorAt D k m η δ x (D.archive i) = if δ then 0 else x (D.live i) :=
  key_archive d η δ x _ _ (fun i p => p) b

include d o in
theorem direct (k₀ : V) (a : k₀ ∈ m.special) (b : ∀ r ∈ D.keys m, x r = y r) :
    (readout D m δ x).1 k₀ = (readout D m δ y).1 k₀ ∧
    ∀ w ∈ m.bands, (readout D m δ x).2 w.key = (readout D m δ y).2 w.key := by
  let X := x ∘ focus D δ
  let Y := y ∘ focus D δ
  have eq : ∀ i ∈ m.special, X i = Y i := by
    intro i p
    apply b
    unfold focus
    split
    · exact d.archived p
    exact d.live_key.mpr p
  obtain ⟨g,u⟩ := o.depends Y X eq
  obtain ⟨s,t⟩ := (o.explicit X).1
  obtain ⟨v,j⟩ := (o.explicit Y).1
  exact ⟨(s _ a).trans ((g _ a).trans (v _ a).symm),
    fun w p => (t _ p).trans ((u _ p).trans (j _ p).symm)⟩

end
end FastLDMI.Global.Press
