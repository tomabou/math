import NR15.Tier.FoldDepart
/-! The surface computed from the physically stored data agrees
with every cross-group entry queried by the ledger. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Fold
open NR53 NR53.Packing NR53.Phys NR53.Phys.Bands NR53.Front Finset NR15.Run
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d f k l m b : ℕ}
  {x : Cabinet F} {i j a : Fin n}

variable {q r s : Slot x} {p : Level.Sound n x}

open Matrix NR53.Skew NR53.Skew.Hubs NR53.Phys.Drain NR53.Wedge
open NR15.Flag.Ordered (Slice)
namespace Wave
variable {U H : Type} {D : Skew.Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {h : Fin n → Pile F}
  {A B C : Square F n} {π : Fin n → ℤ}
  {G L : Type} [DecidableEq L] {τ : Reprice.Task G n}
  {f₀ : L → G} {pay : L → ℤ} {T : Set H}
  {M : (Fin n → F) →ₗ[F] (Fin n → F)} {ρ : Fin n → Fin n}

theorem displayed {K : Grid F} (v : Moves p C (evolution x K)) :
    Display p (evolution x K) (survey x K) := by
  constructor
  · intro i j e f
    rw [survey,surfaced,rectangle_in _ (show i.val < Level.count (book x).1 from e) (j.isLt.trans_eq (to_width p).symm),correct,
      ite_eq_left (show j.val < Level.count (book x).1 from f)]
  · intro i j e f h
    rw [survey,surfaced,rectangle_in _ (show i.val < Level.count (book x).1 from e) (j.isLt.trans_eq (to_width p).symm),correct,
      ite_eq_right (show ¬j.val < Level.count (book x).1 from f),
      ite_eq_right (mt (shifts_iff p i j).mp h),end_val p K e]
  rintro q i j e f ⟨u,m⟩
  rw [survey,surfaced,rectangle_in _ (show i.val < Level.count (book x).1 from e) (j.isLt.trans_eq (to_width p).symm),correct,
    ite_eq_right (show ¬j.val < Level.count (book x).1 from f),
    ite_eq_left ((shifts_iff p i j).mpr ⟨q,u,m⟩),left_at m,Nat.add_sub_cancel,
    end_val p K e,v.freeze m e f,addend]
  simp only [(more p q).exitAt j m,show (book x).1 = Uncut.thin x from rfl,
    thin_flow,thin_count,thin_width,row_val p K q j,col_val p K e q]
  rw [action]
  change _ + (if ink x (hub p q) then _ else _) = _
  split <;> rfl

theorem full {c : Fin n → F} {K : Grid F} (p : Level.Sound n x)
    (u : Uncut.Depicts (Level.count x) C c K)
    (h : Physical x (shade x C)) (g : Sums n x) :
    Full n x (survey x K) :=
  ((moves p u).reads h g (displayed (moves p u))).full h

end Wave
end NR15.Tier.Fold
