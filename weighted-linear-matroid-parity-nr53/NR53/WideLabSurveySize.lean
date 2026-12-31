import NR53.WideLabSurveySound
import NR53.WideLabUpperWaveSizes
import NR53.StreamRateBuild

/-! Bound records by actual pivot height, independent of the number of chain entries. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.UpperFile
open Matrix Finset Skew Wedge Spin Spin.Deferred Front
variable {F : Type} [Field F] [DecidableEq F]
namespace Wave
variable {x : Wave F}
variable {r : Bool} {root ρ ρ' : Fin x.width → Fin x.width}
  {c : Upper (Fin x.width)} {π p q : Fin x.width → ℤ} {s : Fin x.width → Bool}
  {Δ : Set (Fin x.width)} {Z W : List (Fin x.width)} {w b : ℤ}
  {P₀ P₁ : FamilyOut F (Fin x.width)}
  {A C H : Form F (Fin x.width → F)}
  {A₀ A₁ : Ext F (Fin x.width → F) ≃ₗ[F] Ext F (Fin x.width → F)}
  {t y : Ext F (Fin x.width → F)}
open Refill Phys Postorder.Split Pages.Compressed Phys.Reader.Collect.Balance
variable {M : Mem (Pile F)} {D : ℕ}
open Rounds Phys.Bands
variable {j U R : ℕ} {δ : ℝ}

theorem board_rows (x : Wave F) : (rowSet x.width x.board.2.1).card ≤ 2*x.height := by
  have g := row_count x.flips x.job
  have f := row_count (Flip.changed x.flipArg) x.job
  change (rowSet x.job.width x.board.2.1).card ≤ _
  have h : rowSet x.job.width x.board.2.1 ⊆ rowSet x.job.width x.flips ∪
      rowSet x.job.width (Flip.changed x.flipArg) := by
    intro i w
    rw [mem_union]
    have z := (mem_filter.mp w).2
    by_cases a : x.flips i.val = true
    · exact .inl (mem_filter.mpr ⟨mem_univ _,a⟩)
    apply Or.inr
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rw [Flip.changed,tab_in _ _ (show i.val < x.flipArg.1.1 from i.isLt)]
    exact (ite_eq_right a).trans z
  refine (card_le_card h).trans ((card_union_le _ _).trans ?_)
  rw [← g,← f,two_mul]
  exact Nat.add_le_add (le_max_left _ _) (le_max_right _ _)

theorem Eligible.selected (u : Eligible x M D Z) : Z.length ≤ x.height := by
  obtain ⟨_,_,t,_⟩ := u.valid.licensed
  have p := ((enumerate_spec x.live x.width).named (P:=Z.toFinset)
    (fun i => by rw [List.mem_toFinset]; exact (t.readable.flip i).symm)
    (List.toFinset_card_of_nodup t.unique)).1
  rw [← p,← enumerated (enumerate_spec _ _)]
  exact active_le x

theorem Eligible.records (g : Eligible x M D Z) (scale : 2*x.height ≤ j) :
    x.notes.1 ≤ 6*j+2 := by
  have b : x.notes.1 ≤ 4*(rowSet x.width x.board.2.1).card+2+Z.length := g.valid.result.2
  have w := board_rows x
  have z := g.selected
  omega

theorem Eligible.archive (g : Eligible x M D Z) (scale : 2*x.height ≤ j)
    (a : ArchiveSpace R U x.width j x.old.1 D) (e : 0 < δ) :
    archiveBill δ x.operand Z.length D ≤ 3824*trimmedPage δ R U := by
  have b := (board_rows x).trans scale
  exact (price_mono e le_rfl le_rfl b (show Z.length ≤ 2*j by have := g.selected;omega)
    le_rfl).trans (a.pages e)

/-! Combine setup and contact reconstruction prices. -/
section
open Contacts.Remap

theorem invoice_positive (a : ArchiveSpace R U x.width j x.old.1 D)
    (e : 0 < δ) : 1 ≤ trimmedPage δ R U :=
  (Nat.one_le_cast.mpr (by have := a.many;omega)).trans (a.short e)

theorem product_cover (scale : 2*x.height ≤ j) (a : ArchiveSpace R U x.width j x.old.1 D)
    (e : 0 < δ) :
    WideChoice.tariff (9/4+δ) x.height x.width ≤ trimmedPage δ R U := by
  have h := a.high
  have v := a.wide
  have f := WideChoice.increase (s:=9/4+δ) (by linarith)
    (by omega : x.height ≤ R) (by omega : x.width ≤ U)
  exact f.trans (le_mul_of_one_le_right (WideChoice.nonneg ..)
    (one_le_pow₀ (Nat.one_le_cast.mpr (logFactor_pos _))))

end

end Wave

end NR53.Branched.UpperFile
