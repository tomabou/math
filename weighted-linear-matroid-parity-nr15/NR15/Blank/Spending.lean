import NR15.Root.MdFrontier

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Blank


open NR53 NR53.Branched NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred
open NR53.Wedge.Spin.Deferred.Nested NR53.Wedge.Spin.Deferred.Nested.Cut
open NR53.Wedge.Recover Ledger Ledger.Masks Ledger.Masks.Palette Ledger.Columns
open Finset Matrix Skew
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n o j t u k m : ℕ}
  {θ ρ φ : Fin n → Fin n} {π χ τ : Fin n → ℤ}
  {Q : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {c d a b : Upper (Fin n)} {α : Spin.Structure (Fin n)} {l : ℤ}
  {I : Finset ℕ} {ζ : Fin n} {x : Gauge} {w : Set (Fin n) → Prop}

def spent (w : Set (Fin n) → Prop) (i : Fin n) : Upper (Fin n) → ℕ
  | .real _ => 0
  | .cut .. => 0
  | .merge c d => spent w i c + spent w i d
  | .rise l c => spent w i c + if i ∈ c.zone ∧ w c.zone then l.toNat else 0

theorem spent_out (h : ζ ∉ c.zone) : spent w ζ c = 0 := by
  induction c with
  | real | cut => rfl
  | merge c d left right =>
    rw [spent,left (fun p => h (.inl p)),right (fun p => h (.inr p)),add_zero]
  | rise l c ih =>
    rw [spent,ih h,ite_eq_right (fun p => h p.1),add_zero]

theorem spent_small (up : Upward w) (h : ¬w c.zone) : spent w ζ c = 0 := by
  induction c with
  | real | cut => rfl
  | merge c d left right =>
    rw [spent,left (fun p => h (up Set.subset_union_left p)),
      right (fun p => h (up Set.subset_union_right p)),add_zero]
  | rise l c ih =>
    rw [spent,ih h,ite_eq_right (fun p => h p.2),add_zero]

theorem split_zone (z : Choice w x o c d I) : c.zone = d.zone := by
  induction z with
  | real | hold => rfl
  | merge _ _ f g => exact congrArg₂ (fun u v : Set (Fin n) => u ∪ v) f g
  | rise _ _ f => exact f

theorem spent_le (z : Choice w x o c d I) (up : Upward w)
    (sep : c.Separate) (s : x.2 = 1) : spent w ζ c ≤ x.1 := by
  induction z with
  | real | hold => exact Nat.zero_le _
  | @merge o x c d a b I J u v f g =>
    rw [spent]
    by_cases e : ζ ∈ c.zone
    · rw [spent_out (Set.disjoint_left.mp sep.2.2 e),add_zero]
      exact f sep.1 s
    · rw [spent_out e,zero_add]
      exact g sep.2.1 s
  | @rise o x l c d I miss p f =>
    by_cases h : w c.zone
    · have y : l.toNat ≤ x.1 := le_of_not_gt (fun e =>
        miss ⟨⟨s,e⟩,(split_zone p) ▸ h⟩)
      have a : step x l = (x.1-l.toNat,x.2) := ite_eq_right (not_lt.mpr y)
      have m := f sep (by rw [a];exact s)
      rw [a] at m
      dsimp only at m
      rw [spent]
      split <;> omega
    · rw [spent,spent_small up h,ite_eq_right (fun q => h q.2),add_zero]
      exact Nat.zero_le _

theorem high (z : Choice w x o c d I) (site : c.Site l α) (i : ζ ∈ α.zone) :
    (x.1:ℤ) < l + spent (fun _ => True) ζ c := by
  induction z with
  | real => exact False.elim site
  | hold h _ =>
    obtain ⟨rfl,rfl⟩ := site
    rw [spent]
    have g := h.2
    omega
  | merge _ _ f g =>
    rw [spent]
    rcases site with e|e
    · have := f e; omega
    · have := g e; omega
  | @rise o x v c d I miss p f =>
    have s : c.Site l α := site
    have g := f s
    have k : x.1 ≤ (Cut.step x v).1 + v.toNat := by
      unfold Cut.step
      split <;> dsimp only <;> omega
    rw [spent,ite_eq_left (And.intro (s.zone i) trivial)]
    omega


end NR15.Blank
