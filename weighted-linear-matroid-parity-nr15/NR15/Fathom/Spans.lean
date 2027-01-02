import NR15.Survey.Paid
import NR15.Sounding.Post
import NR15.Tier.ZjPack
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Fathom

open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u v r z x y : ℕ} [NeZero n]
  {i j : Fin n} {V : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {m : Mem Bool} {Z : List (Fin n)} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}

open NR53.Repair.Actual.Observed NR53.Phys.Reader
variable {vs : Fast.Ranges} {o : ℕ} {p : Mouth.Scale} {cap : Fin n → ℕ}
  {g : Mem ℕ} {sel : Mem Bool} {f : ℕ → Prop}

theorem valid_spans (h : Hull.Given n d N H Q κ D p₀ μ m) :
    Runs.Valid (jobAt n κ) D := by
  have z := h.sound.blocks
  obtain ⟨β,_,_,_,_,_,_,h,a,_⟩ := h.witness
  have t := h.taped
  refine ⟨z,?_,fun _ _ => rfl,fun _ _ => rfl,Nat.zero_le _,?_,?_⟩
  · apply Postorder.sound (e:=Equiv.refl _) (L:=β.zone)
    have b := t.span
    rw [zero_add,← a] at b
    exact b
  · intro _ _ e
    exact (Bool.false_ne_true e).elim
  intro o b
  obtain ⟨j,_,f,hj,_⟩ := t.colors (Nat.zero_le o)
    (by rw [zero_add,← a];exact b)
  change (κ.2.1.2 o).1 = j.val at f
  change rectangle κ.1 n κ.2.2 o j.val = 1 at hj
  rw [rectangle_in _ (show o < κ.1 from b) j.isLt] at hj
  change κ.2.2 o (κ.2.1.2 o).1 = 1
  rwa [f]


def file (n d : ℕ) (κ : Replace.Packet F) := emptyPage n d (fun _ => 0) (fun _ => 0) κ

theorem correct_spans (j : Hull.Given n d N H Q κ D p₀ μ m) :
    Fast.Good (file n d κ) (ranges n κ D p₀) := by
  have v := valid_spans j
  have z := j.sound.blocks
  have h : κ.2.1.1 = n := j.sound.width
  have w := j.sound.tracks
  refine ⟨z,?_,?_,?_⟩
  · intro k b i e
    change k < D.1 at b
    change i < n at e
    change cut D k ≤ Runs.Short.grid (layout n κ) D k i ∧
      Runs.Short.grid (layout n κ) D k i ≤ cut D (k+1)
    rw [Runs.Short.grid_read b e,start_value v b e]
    exact ⟨le_max_left _ _,max_le (z.step _ b).le
      (Pages.seen_by (x:=(jobAt n κ).1) (z.upper b) ⟨i,e⟩)⟩
  · intro k b o l u i e
    dsimp only [ranges,Fast.spans] at b l u
    change i < n at e
    have m := u.trans_le (z.upper b)
    change ((jobAt n κ).flags o).2.2.2.2 i = true ↔
      Runs.Short.grid (layout n κ) D k i ≤ o
    rw [Runs.Short.grid_read b e,start_value v b e,max_le_iff,and_iff_right l,
      ← v.present b l u e,Runs.area_iff m,and_iff_right (show i < (jobAt n κ).width from e)]
  intro k b o l u i e f
  dsimp only [ranges,Fast.spans] at b l u
  change i < n at e
  change Fast.targets (layout n κ) D p₀ k i = o
  rw [Fast.targets_at b e]
  change p₀ (k*κ.2.1.1+tab 0 n id i) = o
  rw [h,tab_in _ _ e,id_eq]
  change κ.2.2 o i - (if decide (i = (κ.2.1.2 o).1) then 1 else 0) ≠ 0 at f
  have g : i ≠ (κ.2.1.2 o).1 := by
    intro r
    have t : κ.2.2 o (κ.2.1.2 o).1 = 1 := v.unit o (u.trans_le (z.upper b))
    rw [r,t,ite_eq_left (decide_eq_true rfl),sub_self] at f
    exact f rfl
  rw [ite_eq_right (show decide (i = (κ.2.1.2 o).1) ≠ true from
    fun p => g (of_decide_eq_true p)),sub_zero] at f
  simpa only [h] using w k b o l u i (e.trans_eq h.symm) g f


end NR15.Fathom
