import NR15.Root.MdCycleBook
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested.Cycle
open Matrix Finset Module Skew Branched
open Wedge.Recover Ledger Crop
open scoped symmDiff Classical
variable {V F : Type} [Field F] [DecidableEq F] [Fintype V] [DecidableEq V] {n : ℕ}
variable {r₀ : Bool} {g : V}
  {B B' : Base V n} {D D' : V → Act F n} {θ ρ φ : Fin n → Fin n} {π₀ π χ τ π₁ χ₂ p₂ s₂ : Fin n → ℤ}
  {l : ℤ} {i j a₀ b₀ : Fin n} {H M N K : Form F (Fin n → F)}
  {Γ Γ' : V → Upper (Fin n)} {U U' : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {P : V → Tagged F (Fin n) (Fin n)}
  {l₀ l₁ : List V} {S₀ S₁ : Finset V}
  {c d a₁ a₂ : Upper (Fin n)} {β β' : Spin.Structure (Fin n)}
  {Q Q' : FamilyOut F (Fin n)}
  {A₀ A₁ G₀ G₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {R T : Ext F (Fin n → F) →ₗ[F] F}
  {X Y W : List (Fin n)}
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
local notation "Test" => Ext F (Fin n → F) →ₗ[F] F
local notation "Iso" => (Fin n → F) ≃ₗ[F] (Fin n → F)

variable {O O' : V → FamilyOut F (Fin n)} {k : ℕ} {δ : ℤ} {η : Fin n → ℤ}
  {f : Fin n → Fin n → Prop} {E E' : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r p h : ℕ} {J V₀ : Selection p} {S S' : Selection r} {a : Layout p S n} 
  {A : Mat F r p} {w₀ : Fin p → ℤ} {L : Prices r h}
  {e e' : Fin n ≃ Fin n} {v w : Act F n} {X₀ : Set (Fin n)}
local notation "emb" => (Function.Embedding.refl (Fin n))
local notation "incl₀" => (incl F e.toEmbedding)

open NR53.Branched.Rescan.Period
variable {z₁ w₁ : Mem ℕ} {u : Ids} {p₀ : Mem ℤ}
    {v₀ : Leaf F} {r₁ : Ledger.Palette} {d₁ : Binder F}
    {ι : Type*} {Λ : ι → ℝ}


namespace Indices
variable (hi : Indices e z₁ w₁)
include hi

theorem tones (q : Tones r₁ X₀ χ) :
    Tones (pigment n z₁ w₁ r₁) (e ⁻¹' X₀) (χ ∘ e) := by
  refine ⟨fun i u => ?_,fun i u b => hi.hit i (q.whereRow (e i) u ?_)⟩
  · rw [Function.comp_apply,hi.bit,q.sign (e i) u]
  · rwa [hi.bit] at b

theorem grid {a b : Ids} {i j : Fin n} (M : Grid F)
    (s : ∃ k < a.1, a.2 k = (e i).val) (t : ∃ k < b.1, b.2 k = (e j).val) :
    remapGrid z₁ (image w₁ a) (image w₁ b) M i.val j.val = M (e i).val (e j).val := by
  rw [remapGrid,written (hi.hit i s),written (hi.hit j t),hi.direct,hi.direct]

theorem shows (q : Shows v₀ r₁ X₀ v.touched π v.map v.form)
    (t : Tones r₁ X₀ χ) (m : Moved e v w) :
    Shows (leaf z₁ w₁ (image w₁ r₁.2) v₀) (pigment n z₁ w₁ r₁)
      (e ⁻¹' X₀) w.touched (π ∘ e) w.map w.form := by
  have cells := hi.listed (X₁:=e ⁻¹' X₀) q.matrix.cells (fun _ => Iff.rfl)
  have keys := hi.listed q.matrix.names m.touched
  refine ⟨⟨cells,?_,fun i a => q.matrix.subset ((m.touched i).mp a),?_,keys,?_,?_⟩,?_,?_⟩
  · intro i b
    have g := m.action (axis F i)
    rw [incl_axis] at g
    change v.map (axis F (e i)) = _ at g
    rw [q.matrix.local_map _ b] at g
    funext j
    rw [← coord_eq e j (w.map _),← g]
    exact (congrFun (incl_axis e.toEmbedding i (F:=F)).symm (e j)).trans (coord_eq e j _)
  · intro i b
    change Ledger.index (image w₁ v₀.1.1.group) 0 (fun k => v₀.1.1.price (z₁ k)) i.val = _
    rw [cells.read _ _ b,hi.direct,q.matrix.price _ b];rfl
  · intro j b x
    rw [← coord_eq e j (w.map x),← m.action,
      q.matrix.fixed _ (mt (m.touched j).mpr b),coord_eq]
  · intro j b i a
    have g := m.action (axis F i)
    rw [incl_axis] at g
    have j₀ := (m.touched j).mp b
    change remapGrid z₁ (image w₁ v₀.1.1.keys) (image w₁ v₀.1.1.group) v₀.1.1.body j.val i.val = _
    rw [hi.grid _ ((listed_iff.mp q.matrix.names).2.1 _ j₀)
      ((listed_iff.mp q.matrix.cells).2.1 _ a),q.matrix.read _ j₀ _ a]
    exact (congrFun g (e j)).trans (coord_eq e j _)
  · intro i
    change Ledger.index (image w₁ v₀.1.1.keys) false (fun k => v₀.1.2 (z₁ k)) i.val = true ↔ _
    by_cases b : i ∈ w.touched
    · rw [keys.read _ _ b,hi.direct,q.used,← m.touched]
    have d : ¬∃ k < (image w₁ v₀.1.1.keys).1, (image w₁ v₀.1.1.keys).2 k = i.val := by
      rintro ⟨k,l,h⟩
      obtain ⟨a,p,d⟩ := (listed_iff.mp keys).1 _ l
      exact b (Fin.ext (d.trans h) ▸ p)
    simp [erased d,b]
  · intro i a j b
    rw [m.qform,at_entry]
    change _ = v.form.val (axis F (e i)) (axis F (e j))
    rw [← q.block _ a _ b]
    simp only [Ledger.value,Flip.cell,hi.bit,leaf]
    by_cases h : r₁.1 (e i).val = true
    · rw [ite_eq_left h,ite_eq_left h,hi.grid _ (t.whereRow _ a h) ((listed_iff.mp q.matrix.cells).2.1 _ b)]
    rw [ite_eq_right h,ite_eq_right h]
    by_cases g : r₁.1 (e j).val = true
    · rw [ite_eq_left g,ite_eq_left g,hi.grid _ (t.whereRow _ b g) ((listed_iff.mp q.matrix.cells).2.1 _ a)]
    rw [ite_eq_right g,ite_eq_right g]

end Indices
end NR53.Wedge.Spin.Deferred.Nested.Cycle
