import NR15.Tier.Stars
import NR15.Tier.WeightedCode

/-! The exterior representatives and the rank profile of the residual
restricted to common coordinates specify a single realized selection. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Trim
open NR53 NR15.Tier.Stream
variable {F I W : Type} [Field F] [DecidableEq F] [Preorder W] {n : ℕ} {X : Grid F}
  {a b : Mem ℕ} {z : I → ℕ} {c : Ids} {w : Mem ℤ} {s : Fin n → W}

def compact (n : ℕ) (X : Grid F) (a b : Mem ℕ) (w : Mem ℤ) (c : Ids) :=
  rectangle c.1 n (fun k i => stripped X a b w n i (c.2 k))

def inner (n : ℕ) (X : Grid F) (a b : Mem ℕ) (w : Mem ℤ) (c : Ids) :=
  let p := Profile.indexed c.1 n (compact n X a b w c) w
  tab false n (fun i => decide (p.2.2.2 i < p.1))

def select (n : ℕ) (X : Grid F) (a b : Mem ℕ) (w : Mem ℤ) (c : Ids) :=
  join n (picked X a w n) (join n (picked (reduced X a w n) b w n) (inner n X a b w c))

namespace Shape
variable (h : Shape n X a b z c)
  (ord : ∀ i j : Fin n, w i.val ≤ w j.val → s i ≤ s j)

theorem compress (w : Mem ℤ) :
    h.erase ∘ (column (stripped X a b w n) z : Fin n → I → F) =
      (block c.1 n (compact n X a b w c)).col := by
  funext i k
  change stripped _ _ _ _ _ i.val (z (h.read k)) = compact _ _ _ _ _ _ k.val i.val
  rw [h.read_addr,compact,rectangle_in _ k.isLt i.isLt]

include h ord in
theorem common : Mask F (column (stripped X a b w n) z) s (inner n X a b w c) := by
  let Z := compact n X a b w c
  let p := Profile.pivot (min c.1 n) n (Profile.weighted c.1 n Z w)
  have t : Tiers F (column (stripped X a b w n) z) s p := by
    apply Tiers.of_linear h.erase h.decode (h.recover w)
    rw [h.compress]
    exact Profile.weighted_tiers w s ord _ _
  apply t.transfer _ Subtype.val_injective
  ext i
  have e : i ∈ Set.range p ↔
      (Profile.indexed c.1 n Z w).2.2.2 i.val < min c.1 n := (Profile.weighted_back _ _ _ _ i).symm
  rw [e]
  constructor
  · intro g
    exact ⟨⟨i,(mem_ids _ _).mpr (by
      rw [inner,tab_in _ _ i.isLt,decide_eq_true_eq]
      exact g)⟩,rfl⟩
  · rintro ⟨⟨i,r⟩,rfl⟩
    rw [mem_ids,inner,tab_in _ _ i.isLt,decide_eq_true_eq] at r
    exact r

include h ord in
theorem correct : Mask F (column X z) s (select n X a b w c) :=
  h.first.restore ord ((h.second w).restore ord (h.common ord))

end Shape
end NR15.Tier.Trim
