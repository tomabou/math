import NR53.BandsPath
import NR53.InitLabPeriodJob
import NR53.PageWidth

/-! The active row strip has exactly the number of rows of the processed cell. The upper layout has no reserved heavy child. -/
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
include q

theorem empty_strip (b : Bool) : (x.board.slice true b).1 = 0 := by
  rw [LayoutIn.board,q.dim]
  let y := Packing.layout n n x.info
  apply Nat.eq_zero_of_not_pos
  intro t
  let i : Fin n := (y.listed_slice true b).atId ⟨0,t⟩
  have e : y.late i.val = true := ((y.listed_slice true b).hit ⟨0,t⟩).2.1
  have m : (x.info i.val).1 = n := of_decide_eq_true (Bool.and_eq_true_iff.mp e).1
  rw [q.info i] at m
  exact (a.pin i).isLt.ne m

theorem span_exact (b : Bool) :
    x.board.span b = 2 + (L.toFinset.filter (fun i => γ i = b)).card := by
  rw [LayoutIn.board,q.dim,Packing.Board.span,← Packing.Board.lineLength]
  have e := (Packing.layout n n x.info).listed_line b
  congr 1
  have ok (i : Fin n) : ((x.info i.val).2.1 = true ∧ (x.info i.val).2.2 = b) ↔
      i ∈ L.toFinset.filter (fun i => γ i = b) := by
    simp [q.info,q.active]
  apply le_antisymm
  · let f := fun i => (⟨e.atId i,(ok _).mp (e.hit i)⟩ :
        ↥(L.toFinset.filter (fun i => γ i = b)))
    have v : Function.Injective f := fun _ _ t => e.inj (congrArg Subtype.val t)
    simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective f v
  let f := fun i => (⟨e.atId i,(ok _).mp (e.hit i)⟩ :
      ↥(L.toFinset.filter (fun i => γ i = b)))
  have v : Function.Surjective f := by
    intro i
    obtain ⟨k,g⟩ := e.onto _ ((ok i).mpr i.property)
    exact ⟨k,Subtype.ext g⟩
  simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_surjective f v

theorem span_rows : x.board.span true = 2 + (Bands.rows γ L).card := by
  rw [q.span_exact]
  congr 2
  ext i
  simp [Bands.rows]

theorem total : x.board.span true + x.board.span false = 4 + L.toFinset.card := by
  rw [q.span_exact,q.span_exact]
  have m := card_filter_add_card_filter_not (s:=L.toFinset) (fun i => γ i = true)
  simp only [Bool.not_eq_true] at m
  omega

theorem area : Packing.area x.board ≤
    ((n:ℝ)+2)*((Bands.rows γ L).card + 3 : ℝ) := by
  have e : x.board.n = n := q.dim
  have b : (x.board.span false : ℝ) ≤ (n:ℝ)+2 := by
    exact_mod_cast ((Packing.length_cap x.board false).trans_eq (congrArg (·+2) e))
  have k : x.board.start true = 2 + (Bands.rows γ L).card := by
    have m := q.span_rows
    rwa [Packing.Board.span,q.empty_strip,Nat.add_zero] at m
  rw [Packing.area,q.empty_strip,k,e]
  push_cast
  nlinarith [Nat.cast_nonneg (α:=ℝ) (Bands.rows γ L).card]

end Displayed

end NR53.Branched.Rescan.Period
