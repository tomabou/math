import NR53.InitLabPeriodArea
import NR53.FirecrestFull
import NR53.PageSize

/-! Read off the actual shortest-search layout dimensions and certify the reserved source and probe slots. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Finset Front Phys Skew Skew.Hubs Wedge
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n D d e u r m N t k a b l : ℕ} {x y : Cabinet F} {h g z : Pile F}
  {i j : Fin n}
open Matrix Bands
open scoped Classical
variable {p s : Fin n → ℤ} {L : Set (Fin n)} {γ : Fin n → Bool}
  {b : Fin n}
open Phys.Bands.Level Tables
variable {C : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n} {H : ℕ}
open Wedge.Recover Phys.Reader
variable {B : Plate F n} {P : FamilyOut F (Fin n)}
  {u : Fin n → Pile F} {G U : Type} {D₀ : Family F (Fin n) U}
  {R : Hubs D₀ G} {S : Set G} {ρ z₀ : Fin n → F} {w v : ℤ}
variable {π : Fin n → ℤ} {a : Partition n}
  {A : Tagged F (Fin n) (Fin (m+n))} {Q : Fin n → Tagged F (Fin n) (Fin (m+n))}
variable {t₁ : Palette n m}
open Recovery Recovery.Groups
variable {o : Mem Packing.Info} {val : Mem ℤ} {l₀ : Mem Pointer} {g₀ : Grid F}
open Recovery.Book Recovery.Labels Substitute Substitute.Pool Force
variable {x : LayoutIn F} {r₀ : Recovery.Book.Argument F}

namespace Displayed
variable (q : Displayed x a γ p u j L)
    (c : OpenCard B a γ s p u j L t P) (pg : Recovery.Book.page r₀ = x.page)
include q pg

theorem sizes :
    (Recovery.Book.heavy r₀).fullRows = (Bands.rows γ L).card + 3 ∧
      (Recovery.Book.heavy r₀).fullWidth = L.toFinset.card + 5 := by
  unfold Recovery.Book.heavy Recovery.Book.update Recovery.Book.input
  rw [pg]
  change x.board.span true+1 = _ ∧ x.board.span true+1+x.board.start false+
    (x.board.slice true false).1 = _
  have h := q.span_rows
  have y := q.total
  rw [Nat.add_assoc (x.board.span true+1),← Packing.Board.span]
  omega

theorem actual_size : Recovery.Book.size r₀ = n := by
  rw [Recovery.Book.size,pg];exact q.dim

theorem sheet_size : (Recovery.Book.sheet r₀).1 = n+2 := by
  rw [Recovery.Book.sheet,pg]
  exact congrArg (· + 2) q.dim

theorem address : Recovery.Book.pivot r₀ = j.val := by
  rw [Recovery.Book.pivot,pg];exact q.pivot

theorem done : Recovery.Book.loadPage r₀ = r₀ := by
  apply Recovery.Book.stable
  simp only [Recovery.Book.pending,q.sheet_size pg]
  simp

include c
theorem full : (Recovery.Book.heavy r₀).FullSize := by
  have z := (q.live c).sized (u:=x.bit) (g:=x.value)
  have b : (Recovery.Book.input r₀).b = 0 := by rw [Recovery.Book.input,pg];exact q.empty_strip _
  refine ⟨?_,fun i => False.elim (Nat.not_lt_zero _ (i.isLt.trans_eq b))⟩
  have h : (Recovery.Book.input r₀).Size := by
    rw [Recovery.Book.input,pg,LayoutIn.page,LayoutIn.board,q.dim]
    exact z
  exact ⟨h.pos,h.width,h.groups,h.purePairs,h.shared,h.firstRows⟩

end Displayed

end NR53.Branched.Rescan.Period
