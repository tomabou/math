import NR15.Tier.Tiny
/-! In a two-axis cell, the unique nonempty label must be a nonzero
multiple of the coordinate vector away from the centre. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Deal
open NR53 NR53.Phys NR53.Skew NR53.Wedge NR53.Branched NR15.Root.Tags NR53.Front
open Finset Matrix Module SignedTerminal Trim
variable {F : Type} [Field F] [DecidableEq F] {x : Hand F}
  {n : ℕ} {X : Cabinet F} {ρ : Fin n → Fin n} {j : Fin n} {f : Axis x ↪ Fin n}
  {price : Fin n → ℤ} {Y : Matrix (Fin n) (Fin n) F} {W : Fin n → Fin n → F} {a : Alt Y}
  {raw : Selection (pairs x) → Channel F (Fin n)}

theorem other_unique (u : pairs x = 1) (k i v : Axis x) (b : k ≠ v) (t : i ≠ v) :
    k = i := by
  have s (j r : Axis x) : j.1 = r.1 := by
    apply Fin.ext
    have := j.1.isLt
    have := r.1.isLt
    omega
  suffices k.2 = i.2 from Prod.ext (s k i) this
  have p := mt (Prod.ext (s k v) (x:=k) (y:=v)) b
  have q := mt (Prod.ext (s i v) (x:=i) (y:=v)) t
  cases e : k.2 <;> cases g : i.2 <;> cases z : v.2 <;> simp_all

namespace Screen
variable (q : Screen x j f price a W raw) (u : pairs x = 1)
include q u

theorem tiny_tiers : Tiers F raw Finset.card (labels (pairs x) tiny) := by
  have g := tiny_bij u
  apply q.tiers
  constructor
  · apply linearIndependent_of_top_le_span_of_card_eq_finrank
    · rw [Set.range_comp,g.2.range_eq,Set.image_univ,q.full]
    rw [Fintype.card_fin,finrank_pi,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,u]
    rfl
  intro m
  refine le_antisymm (above_comp_le ..) (above_le ?_)
  intro y hy
  obtain ⟨i,rfl⟩ := g.2 y
  exact mem_above (w:=Finset.card ∘ labels (pairs x) tiny) (y:=i) F _ hy

theorem small_read (h : Site x X ρ j f) (z : rows x = 0)
    (i : Fin tiny.1) (e : labels (pairs x) tiny i ≠ ∅) :
    ∃ c : F, c ≠ 0 ∧ ∀ k : Axis x, query x (smallSave x) i.val (spot x k) =
      c * response (coord F j) (raw (labels (pairs x) tiny i)) (f k) := by
  let V := labels (pairs x) tiny i
  let d := response (coord F j) (raw V)
  have v : d ≠ 0 := by
    intro t
    apply (q.tiny_tiers u).independent.ne_zero i
    exact (q.pure V e).trans ((congrArg (Tree.spoke F j) t).trans (map_zero _))
  obtain ⟨l,r⟩ := Function.ne_iff.mp v
  obtain ⟨w,k,rfl⟩ := q.free V l r
  obtain ⟨s,b⟩ := q.centre
  have nz : i.val ≠ 0 := mt (tiny_empty u i).mpr e
  have g : d (f k) ≠ 0 := r
  refine ⟨(d (f k))⁻¹,inv_ne_zero g,fun m => ?_⟩
  simp only [query,z,spot,Nat.add_sub_cancel,h.address,h.root,ite_eq_right nz]
  by_cases y : f m = j
  · rw [ite_eq_left (congrArg Fin.val y),not_ne_iff.mp (fun u => (q.free _ _ u).1 y),mul_zero]
  rw [ite_eq_right (mt Fin.ext y),other_unique u m k s (by rintro rfl;contradiction) (by rintro rfl;contradiction)]
  exact (inv_mul_cancel₀ g).symm

end Screen
end NR15.Tier.Deal
