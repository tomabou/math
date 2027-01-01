import FastLDMI.Global.Press.Density

/-! # All delivery invariants for either direction -/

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

include c d in
theorem caps (h : CoversAll S V)
    (trimmed : ∀ i ∉ m.special, η i ≠ 0 → a ≤ q i ∧ q i ≤ a+2*l) (δ : Bool) :
    Cheap (γ+150) S (stage D k s q a l m η δ) := by
  obtain ⟨p,src,o⟩ := c.compact
  constructor
  · intro x
    exact (core_le o D η δ x).trans (Nat.mul_le_mul_left _ (Nat.le_add_right ..))
  · intro b u
    rcases List.mem_cons.mp u with rfl|z
    · exact h.1
    obtain ⟨w,t,rfl⟩ := List.mem_map.mp z
    exact h.2 w.bucket (c.labels w t).1 (c.labels w t).2
  · exact count c D η l δ
  · intro i b
    obtain ⟨i,rfl,z⟩ := (span d).mp b
    exact depth d c z
  · intro w u r b g
    obtain ⟨i,rfl,z⟩ := (span d).mp b
    rcases List.mem_cons.mp u with rfl|v
    · apply (cover_extra d).mpr
      apply trimmed _ z
      intro y
      apply g
      simp [extra,sign,d.left i,y]
    obtain ⟨w,t,rfl⟩ := List.mem_map.mp v
    apply (covers d).mpr
    apply c.supported w t i z
    intro y
    apply g
    simp [extend,sign,d.left i,y]
  · intro x y b
    exact ⟨core_key d o b,stage_direct d o b⟩

include c d in
theorem natural (h : CoversAll S V)
    (g : V → K) (p : V) (l : ℤ) (δ : Bool) :
    Cheap (γ+150) S (stage D k s q a l m
      (trim k m.price l (baseRow k p u f g)) δ) := by
  refine caps d c h ?_ δ
  intro i z b
  unfold trim at b
  split at b
  · rename_i z'
    rw [c.pivot,c.level _ z] at z'
    exact ⟨z'.1.le,z'.2⟩
  contradiction

include o in
theorem footprint (D : Layout V U) (q : V → ℤ) (a l : ℤ) (η : V → K) (δ : Bool) :
    (stage D k s q a l m η δ).width ≤ (3*γ+2)*side s h := by
  rw [width,add_mul,mul_assoc]
  have z : 1 ≤ side s h := Nat.succ_pos _
  have := o.width
  have := o.sources
  omega

end
end FastLDMI.Global.Press
