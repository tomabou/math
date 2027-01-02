import NR15.Rudder.Select

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Rudder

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

open NR15.Root.High.Logbook

open NR15.Filtered NR15.Radius NR15.Ruler NR15.Fathom
variable {file₀ : Refill.File F} {r₁ : ℕ} {sel₀ : Mem Bool}
local notation "Q₀" => Old.route (id : Fin n → Fin n) file₀ (Middle.silent F n)

open NR15.Log

theorem restrict_chain (h : Sparse.Listed n d file₀ vs) (f : ℕ → Prop) :
    Lifted d (Filtered.chain (shearAt (Q₀)) f file₀.count)
      (Filtered.chain (shearAt (Q₀)) (sub n file₀ f d) file₀.count) := by
  suffices ∀ k ≤ file₀.count, Lifted d (Filtered.chain (shearAt (Q₀)) f k)
      (Filtered.chain (shearAt (Q₀)) (sub n file₀ f d) k) from this _ le_rfl
  intro k p
  induction k with
  | zero => exact Lifted.skip
  | succ k ih =>
    have v := ih (Nat.le_of_succ_le p)
    by_cases b : f k
    · rw [taken b,Filtered.chain,
        show (sub n file₀ f d k) = (((Q₀).top k).val < d) from
        propext ⟨And.right,fun s => ⟨b,s⟩⟩]
      apply v.mul
      rw [Subsingleton.elim (Classical.propDecidable (((Q₀).top k).val < d))
        (inferInstance : Decidable (((Q₀).top k).val < d))]
      unfold shearAt
      apply lift_shear
      intro i b
      have g := h.support k p i b
      exact ⟨fun q => of_decide_eq_true (g.symm.trans (decide_eq_true q)),
        fun q => of_decide_eq_true (g.trans (decide_eq_true q))⟩
    rw [skipped b,skipped (A:=sub n file₀ f d) (fun a => b a.1)]
    exact v

theorem traced (h : Sparse.Listed n d file₀ vs) (e : d ≤ n)
    (s : ∀ k < file₀.count, sel k = true ↔ f k) :
    Log.Traces d (Filtered.chain (shearAt (Q₀)) f file₀.count) (pair n d file₀ vs sel) := by
  obtain ⟨w,r⟩ := compacted h (.inl rfl) s le_rfl
  obtain ⟨v,a⟩ := compacted h (.inr rfl) s e
  exact ⟨w,r.trans (Filtered.same fun _ _ => ⟨fun w => w.1,fun z => ⟨z,Fin.isLt _⟩⟩),
    v,a.symm ▸ restrict_chain h f⟩

theorem traced_packet (h : Hull.Given n d N H Q κ D p₀ μ m)
    (s : ∀ k < κ.1, sel k = true ↔ f k) :
    Log.Traces d (productAt n κ f) (pair n d (Fathom.file n d κ) (Observed.ranges n κ D p₀) sel) :=
  by
    have w := traced (f:=f) (sel:=sel) (Fathom.listed h) h.rows s
    have e : shearAt (Old.route (id : Fin n → Fin n) (Fathom.file n d κ) (Middle.silent F n)) = Reel.step n κ := rfl
    rw [e] at w
    exact w


end NR15.Rudder
