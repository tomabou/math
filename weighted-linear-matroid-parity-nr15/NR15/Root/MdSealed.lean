import NR15.Root.MdStubs
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested
open Matrix Finset Module Skew Branched
open Wedge.Recover Ledger Ledger.Masks Ledger.Masks.Palette Ledger.Columns
open scoped symmDiff
variable {V F : Type} [Field F] [DecidableEq F] [Fintype V] [DecidableEq V] {n : ℕ}
variable {r₀ : Bool} {g : V}
  {B : Base V n} {D D' : V → Act F n} {θ ρ φ : Fin n → Fin n} {π₀ π χ τ π₁ χ₂ p₂ s₂ : Fin n → ℤ}
  {lₗ : ℤ} {j₀ i₀ : Fin n} {H M N K : Form F (Fin n → F)}
  {Γ : V → Upper (Fin n)} {U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {P : V → Tagged F (Fin n) (Fin n)}
  {l₀ l₁ : List V} {S₀ S₁ : Finset V}
  {c d a₁ a₂ : Upper (Fin n)} {β : Spin.Structure (Fin n)}
  {Q Q' : FamilyOut F (Fin n)}
  {A₀ A₁ G₀ G₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {R T : Ext F (Fin n → F) →ₗ[F] F}
  {X Y W : List (Fin n)}
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
local notation "Test" => Ext F (Fin n → F) →ₗ[F] F

variable {O : V → FamilyOut F (Fin n)} {k : ℕ} {δ : ℤ} {η : Fin n → ℤ}
  {f : Fin n → Fin n → Prop} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r p h : ℕ} {J V₀ : Selection p} {S S' : Selection r} {a : Layout p S n} 
  {A : Mat F r p} {w₀ : Fin p → ℤ} {L : Prices r h}


open Replace.Adaptive
open scoped Classical
variable {Δ : Finset (Fin n)} {y : Ext F (Fin n → F)}


variable {n₀ : Notice F} {x₁ : Agenda.Files} {base : V → ℕ} {ω κ : Replace.Packet F}
  {f j : Mem Bool} {σ : Fin n → Bool} {c₀ c₁ : Call F} {x' y' : Grid F}
  {u : ℕ} {Z₀ : List (Fin n)} {H₀ : Form F (Fin n → F)}



open NR15.Root.Weave NR53.Phys NR53.Repair.Actual
variable {s₁ s₀ s' : Fin n → Bool} {g₁ : V} {o : ℕ}


variable [NeZero n] {ν : Replace.Packet F} {x : Grid F}
open Agenda Pack

open NR15.Laurel NR15.Root.Migrate
variable {src dst low : Refill.File F} {t l : ℕ}


local notation "emb" => (Function.Embedding.refl (Fin n))
local notation "scriptW" => sessionAt n₀ n c₀ c₁ x' y'
variable (v : Detailed n₀ x₁ f j (Function.Embedding.refl _) B B.axis (skeleton Γ)
   base src.tape low.tape (↑Δ) c D ρ π H u σ π₀ U l₀ Z₀ H₀ c₀ c₁ x' y')
variable (w : Colors n₀ x₁ f j B D base Γ src.tape low.tape dst.tape Δ s' c ρ π π₀ H u σ)
open Circuit

variable (zd : dst.tape = n₀.script.refreshed n (simulate n₀.script.1 n₀.choices c₀ c₁ x' y'))
  (dd : ∀ i : Fin n, (sessionAt n₀ n c₀ c₁ x' y').charge 0 i = dst.table.2 i.val)
open NR15.Root.Migrate

include v w zd dd

theorem top_patch (b : o ∈ Colors.openSlots n src c)
    (h : ∀ g, Confined (U g) (B.area g))
    (z : ∀ i : Fin n, src.table.2 i.val = π i) :
    NR15.Root.Migrate.Patch src dst (scriptW) o (displace x₁ o) := by
  obtain ⟨d,_,e,g,_⟩ := v.top b.1
  have z' : dst.flags (displace x₁ o) =
      ((scriptW).address (displace x₁ o),(fun _ => 0),n₀.script.target (displace x₁ o),
       n₀.script.duration (displace x₁ o),masks n₀.script.1 (displace x₁ o)) := by
    change dst.tape.2.1.2 _ = _
    rw [zd]
    exact Script.flags d
  refine ⟨w.top_area b.1,?_,?_,?_,high_answer v w b h⟩
  · rw [z'];exact g.symm
  · rw [z'];exact e.symm
  intro i u
  have q := Set.disjoint_left.mp b.2 u
  have m : i ∉ Δ := fun y => q (w.source i y)
  rw [z,← dd,v.start (Λ:=Set.univ) i trivial,ite_eq_right (show i ∉ (↑Δ : Set (Fin n)) from m),
    blend_ordinary q]

theorem low_patch (b : o ∈ Colors.quietSlots n low g Γ base (↑Δ))
    (z : ∀ i : Fin n, low.table.2 i.val = π₀ i) :
    NR15.Root.Migrate.Patch low dst (scriptW) o (displace x₁ (src.count+o)) := by
  have q := mem_packet.mpr ⟨b.1,b.2.1.le⟩
  obtain ⟨d,_,e,_⟩ := v.toInputRules.strict b.1 b.2.1
  have z' : dst.flags (displace x₁ (src.count+o)) =
      ((scriptW).address (displace x₁ (src.count+o)),(fun _ => 0),
       n₀.script.target (displace x₁ (src.count+o)),n₀.script.duration (displace x₁ (src.count+o)),
       masks n₀.script.1 (displace x₁ (src.count+o))) := by
    change dst.tape.2.1.2 _ = _
    rw [zd]
    exact Script.flags d
  obtain ⟨w₀,w₁⟩ := low_answer v b
  refine ⟨w.belowArea q,?_,?_,?_,w₁⟩
  · rw [z'];exact e.symm
  · rw [z'];exact w₀.symm
  intro i u
  have m : i ∉ (↑Δ : Set (Fin n)) := Set.disjoint_left.mp b.2.2 u
  rw [z,← dd,v.start (Λ:=Set.univ) i trivial,ite_eq_right m,blend_hidden (w.enclosed q u)]
  rfl

end NR53.Wedge.Spin.Deferred.Nested
