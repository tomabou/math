import NR53.DunlinChainMoves
import NR53.TidyMask
import NR53.WideLabUpperFactor

/-! The only possible contribution to a row comes from the unique virtual block containing the row index. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Ledger
open Matrix Finset Module Skew
open scoped Classical
variable {F V : Type} [Field F] [DecidableEq F]
  {n m t : ℕ} {e : Fin m ↪ Fin n} {f : Fin t ↪ Fin m}
  {g h : V} {l l' : List V} {B : Base V n} {D D' : V → Act F n}
  {U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {L S : Set (Fin n)} {a b i j : Fin n} {p s : Fin n → ℤ}
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
variable {A Z : Form F (Fin n → F)} {G R : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
variable {H : Form F (Fin m → F)} {Y : List (Fin m)}
  {x : Ext F (Fin n → F)} {X : List (Fin n)}
open Crop
variable [Fintype V] {c : Upper (Fin m)}
  {ρ : Fin m → Fin m} {π χ p₀ s₀ : Fin m → ℤ}
  {k j₀ : Fin m}

theorem patches_off (d : ∀ g ∈ l, i ∉ B.area g) (x : Fin n → F) :
    (patches e B H l).val (axis F i) x = 0 := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    change (localForm e (B.area g) H).val (axis F i) x +
      (patches e B H l).val (axis F i) x = 0
    rw [local_off e H i (d g (List.mem_cons_self ..)),LinearMap.zero_apply,
      ih (fun g' h => d g' (List.mem_cons_of_mem _ h)),zero_add]

theorem patches_at (v : l.Nodup) (h : g ∈ l) (k : i ∈ B.area g) (x : Fin n → F) :
    (patches e B H l).val (axis F i) x = (localForm e (B.area g) H).val (axis F i) x := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    obtain ⟨u,y⟩ := List.nodup_cons.mp v
    change (localForm e (B.area a) H).val (axis F i) x +
      (patches e B H l).val (axis F i) x = _
    rcases List.mem_cons.mp h with rfl|q
    · rw [patches_off (fun g' s r => u ((B.eq r k) ▸ s)),add_zero]
    have t : i ∉ B.area a := fun m => u ((B.eq k m) ▸ q)
    rw [local_off e H i t,LinearMap.zero_apply,zero_add,ih y q]

/-! Pull the sum back to current coordinates. In a separated upper forest each nonzero residual entry must belong to just one cut. -/
theorem hidden_of_internal (h : c.internal k j₀) : k ∈ c.hidden := by
  induction c with
  | real => exact False.elim h
  | cut => exact h.1
  | merge _ _ a b => exact (show _ ∨ _ from h).imp a b
  | rise _ _ a => exact a h

theorem Synced.patched (d : Synced e B D c ρ π χ)
    (r : Upper.Residue c p₀ s₀ H) (s : c.Separate)
    (n₀ : l.Nodup) (all : ∀ g, g ∈ l) :
    (patches e B H l).pull (incl F e) = H := by
  apply form_ext
  intro i j
  change (patches e B H l).val (incl F e (axis F i)) (incl F e (axis F j)) = _
  rw [incl_axis,incl_axis]
  by_cases m : i ∈ c.hidden
  · obtain ⟨g,b⟩ := d.all i m
    rw [patches_at n₀ (all g) b]
    by_cases h : e j ∈ B.area g
    · exact local_entry b h
    have t : H.val (axis F i) (axis F j) = 0 := by
      by_contra y
      obtain ⟨_,_,u,q⟩ := d.hit g
      exact h ((q.zone j).mpr ((u.inside s ((q.zone i).mp b)).mp (r.whereAt _ _ y)))
    rw [t,Form.skew,local_off e H _ h,LinearMap.zero_apply,neg_zero]
  rw [patches_off (fun g _ h => m ((d.hidden _).mpr ⟨g,h⟩))]
  exact Eq.symm (by by_contra y;exact m (hidden_of_internal (r.whereAt _ _ y)))

end NR53.Wedge.Spin.Deferred.Ledger
