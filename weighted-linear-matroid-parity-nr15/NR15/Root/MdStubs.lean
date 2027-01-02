import NR15.Root.MdEmptyTop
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


include v in
set_option maxHeartbeats 800000 in
theorem gives_request (b : o < src.count) (a : Fin n) (t₀ : (src.flags o).1 = a.val)
    (F₀ : Dual F (Fin n → F)) (d₀ : ∀ i, (Refill.tag src n).past o i = F₀ (axis F i)) :
    Question emb B.sockets B U D l₀ H (scriptW) (agreement n₀ f j) (↑Δ)
      (displace x₁ o) (arm n src o) (src.flags o).2.2.1 ((palette n f) a)
      (src.flags o).2.2.2.1 F₀ := by
  change o < src.tape.1 at b
  change (src.tape.2.1.2 o).1 = a.val at t₀
  obtain ⟨h,q,wt,l,g⟩ := v.toInputRules.top b
  refine v.high.ask (v.maps.prepare v.prepared v.earlier v.high.exactMap x')
    v.maps.axis v.all v.active h q ?_ (v.steps.large _ h _ ?_) wt ?_ l
  · intro i
    change masks (sheet n₀.raw n₀.raw.plan) _ i.val = true ↔ (orderTag n src.tape).zone o i
    rw [v.maps.inside.read h (i.isLt.trans_eq v.maps.width),v.maps.top b,
      Pack.Strip.mask,v.maps.upper.flags]
    rfl
  · intro i
    have c : o < x₁.total := by rw [v.maps.files.total];omega
    simp only [logical,rise,v.maps.route,Layout.high,v.maps.files.origin_at c,
      v.maps.files.sizes,decide_eq_true b,ite_true,archiveRow]
    exact d₀ i
  rw [g,t₀]
  simp [colorAt,palette,Branched.signs]

include v w in
theorem high_answer (b : o ∈ Colors.openSlots n src c)
    (h : ∀ g, Confined (U g) (B.area g)) :
    NR15.Root.Migrate.Returns src (scriptW) o (displace x₁ o) := by
  let g := dotProductEquiv F (Fin n) ((Refill.tag src n).past o)
  have r : ∀ i, (Refill.tag src n).past o i = g (axis F i) := fun _ => (dot_axis _ _).symm
  obtain ⟨a,t,_⟩ := v.prepared.unit b.1
  refine top_return (gives_request v b.1 a t g r) r
    (Disjoint.mono_right (fun _ a => w.source _ a) b.2) ?_
    (Ledger.isolate _ h v.close.valid) v.all
  exact fun a => Disjoint.mono_right (fun i b => (v.maps.sync.hidden _).mpr ⟨a,b⟩) b.2

include v in
theorem low_answer (b : o ∈ Colors.quietSlots n low g Γ base (↑Δ)) :
    (scriptW).target (displace x₁ (src.count+o)) = (low.flags o).2.2.1 ∧
      NR15.Root.Migrate.Returns low (scriptW) o (displace x₁ (src.count+o)) :=
  low_return (v.strict b.1 b.2.1) b.2.2

end NR53.Wedge.Spin.Deferred.Nested
