import NR53.PrintShelf
import NR53.ForestView
import NR53.Settlement
import NR53.RecordPair

/-! The complementary coordinates have no saved frames. They are passed through unchanged before applying the root contacts. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Phys.Reader
open Finset Matrix Skew Skew.Hubs Front Wedge Wedge.Spin Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r π : Fin n → ℤ} {h h' : Fin n → Pile F} {j i k : Fin n} {L G : Set (Fin n)}
  {a b root : Fin n → Fin n} {A B C : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {u v : Fin n → Fin n → F} {x y : Fin n → F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {d : Plate F n} {P Q P₁ Q₁ : FamilyOut F (Fin n)} {t : ℕ}
  {α β : Spin.Structure (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {K : Form F (Fin n → F)}
local notation "V" => Fin n → F
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)

theorem untouched (g : View A root h a B u) (b : (h i).2.1 = 0) :
    u i = axis F i ∧ ∀ k, a k = a i → A i k = 0 := by
  cases g.here i with
  | leaf _ _ _ t e => exact ⟨e i rfl,fun k y => t i rfl k y⟩
  | node _ _ _ d =>
    have := d.exists_at i rfl
    omega

theorem whole (g : View A root h a B u) (e : ∀ i, i ∈ L ↔ a i ∈ L)
    (d : ∀ i ∉ L, (h i).2.1 = 0)
    (c : Confined A₀ L) (z : Samples L A₀ u (blocked a A)) :
    Samples Set.univ A₀ u (blocked a A) := by
  have f : Samples Lᶜ (LinearEquiv.refl F (Ext F V)) u (blocked a A) := by
    refine Samples.flat (fun i m => (untouched g (d i m)).1) ?_
    intro i l j _
    rw [blocked,of_apply]
    split
    next w => exact (untouched g (d i l)).2 _ w.symm
    · rfl
  have w (i) (m : i ∈ L) (j) (n : j ∈ Lᶜ) : a i ≠ a j :=
    fun r => n ((e _).mpr (r ▸ (e _).mp m))
  have k := z.join f c (confined_id _ _) disjoint_compl_right
    (fun _ t _ q => ite_eq_right (w _ t _ q))
    (fun _ t _ q => ite_eq_right (w _ q _ t).symm)
  rw [Set.union_compl_self] at k
  exact k

theorem restore_entry (g : View A root h a B u) (m : ∀ i j, a i = a j → B i j = 0)
    (v : Alt B) (i j : Fin n) :
    (matrixForm v).val (u i) (u j) + blocked a A i j = A i j := by
  have b : physical (matrixForm v) = B := by ext x y; exact matrix_at v x y
  rw [Contacts.coordinates,b,blocked,of_apply]
  split
  next l =>
    have t := (g.support i).local_eq (A:=B) (B:=0) (g.support j)
      (fun _ r _ s => m _ _ ((show a _ = a i from r).trans (l.trans (Eq.symm s))))
    rw [t,Matrix.zero_mulVec,dotProduct_zero,zero_add]
  next l => rw [add_zero,← g.cross _ _ l]

/-! Decoding the old forest from its physical plate records. Contractions are certified on the whole ambient space, including artificial coordinates. -/
structure Visible (root : Fin n → Fin n) (π p s : Fin n → ℤ) (L : Set (Fin n))
    (A B : Matrix (Fin n) (Fin n) F) (α : Spin.Structure (Fin n)) : Prop where
  area : α.zone = L
  links : respects root α
  exposure : ∀ i ∉ L, p i = π i
  action : ∃ (P : FamilyOut F (Fin n)) (A₀ : Op) (v : Alt B),
    Spin.Built false α π p s P A₀ ∧ physical (forestForm (matrixForm v) A₀) = A

/-! The exposed hubs, stack indices and label fibres supply all the hypotheses of the physical decoding theorem. -/
section
open Reprice
variable {J U H : Type} {τ : Task J n} {D : Family F (Fin n) U} {R : Hubs D H}
  {T : H → FamilyOut F (Fin n)}

theorem binary (τ : Task J n) : Binary (Recording.label τ) := by
  intro i j k g h a b
  have x : τ.name i = τ.name j := by simpa [Recording.label] using congrArg τ.name g
  have y : τ.name k = τ.name j := by simpa [Recording.label] using congrArg τ.name h
  have m := τ.pairs i x
  have n := τ.pairs k y
  have w := τ.ends j
  grind

theorem segment (R : Hubs D H) (w : Wedge.home R k = k) :
    part (Wedge.home R) k = {i | R.ofAxis i = R.ofAxis k} := by
  ext i
  rw [part,Set.mem_ofPred_eq,Set.mem_ofPred_eq,← home_iff,w]

end

end NR53.Phys.Reader
