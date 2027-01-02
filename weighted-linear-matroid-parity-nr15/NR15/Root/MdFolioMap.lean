import NR15.Root.MdFolioSlots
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
  {l : ℤ} {j₀ i₀ : Fin n} {H M N K : Form F (Fin n → F)}
  {Γ : V → Upper (Fin n)} {U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {P : V → Tagged F (Fin n) (Fin n)}
  {l₀ l₁ : List V} {S₀ S₁ : Finset V}
  {c d a₁ a₂ : Upper (Fin n)} {β : Spin.Structure (Fin n)}
  {Q Q' : FamilyOut F (Fin n)}
  {A₀ A₁ G₀ G₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {R T : Ext F (Fin n → F) →ₗ[F] F}
  {X Y W : List (Fin n)}
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
local notation "Test" => Ext F (Fin n → F) →ₗ[F] F


variable {κ : Archive F (Fin n)} {o : ℕ}


open scoped Classical
variable {slot : V → ℕ} {time : V → ℤ}



variable {cards : V → Ticket F n} {a₀ : Ticket F n}
variable {O : V → FamilyOut F (Fin n)}


variable {μ : Archive F (Fin n)} {f : ℕ → ℕ} {i : ℕ}



variable {start : V → ℕ} {C : Matrix (Fin n) (Fin n) F}


variable {J : Set (Fin n)}
open Replace.Adaptive

open Agenda
variable [NeZero n] {ω κ₁ : Replace.Packet F} {log : Binder F}
  {x : Folio F} {j t : ℕ} {bits : Fin n → Bool} {Δ : Finset (Fin n)}
local notation "emb" => Function.Embedding.refl (Fin n)


theorem Sectors.manifest (u : Sectors B Γ start x.tape)
    (h : Ledger.Closing x.desk emb B D j bits H)
    (p : ∀ i < x.tape.1, ∃ a : Fin n, (x.tape.2.1.2 i).1 = a.val ∧ (orderTag n x.tape).zone i a) :
    Agenda.Source x.orders B (skeleton Γ) B.axis x.upper x.tape start := by
  have own (i) (l : i < x.tape.1) (a : V) (c : start a ≤ i)
      (d : i ≤ start a + (Γ a).nodes) :
      x.desk.item (x.tape.2.1.2 i).1 = B.rank a := by
    obtain ⟨j,e,y⟩ := p i l
    rw [e]
    exact h.owned a j (u.inside a i c d j y)
  refine ⟨rfl,rfl,h.stored.roots,fun g => h.stored.link.pos (B.axis g),?_,?_⟩
  · intro g
    simp only [skeleton,shadow_nodes]
    refine ⟨u.last g,?_⟩
    intro i l
    constructor
    · intro m
      obtain ⟨a,b,c⟩ := u.seen _ l
      have e : B.rank a = B.rank g := (own _ l a b c).symm.trans m
      have : a = g := B.injective (Fin.ext e)
      subst a
      exact ⟨b,c⟩
    exact fun t => own _ l _ t.1 t.2
  intro i l
  obtain ⟨g,b,c⟩ := u.seen _ l
  exact ⟨g,own _ l g b c⟩

theorem Sectors.below (u : Sectors B Γ start ω) :
    Depth ω B (skeleton Γ) start := by
  intro g i h l
  simp only [skeleton,shadow_nodes] at l
  exact fun a v => u.inside g i h l.le a v

theorem sections (u : Sectors B Γ start x.tape)
    (h : Ledger.Closing x.desk emb B D j bits H)
    (p : ∀ i < x.tape.1, ∃ a : Fin n, (x.tape.2.1.2 i).1 = a.val ∧ (orderTag n x.tape).zone i a)
    (s : x.dim = n) (d : x.width = n)
    (y : ∀ i : Fin n, x.mask i.val = true ↔ i ∈ Δ)
    (hi : Reduce.Peel.Wide n x.upper) (lo : Reduce.Peel.Wide n x.tape)
    (ch : Phys.Bands.Compact n x.lit x.upper) (cl : Phys.Bands.Compact n x.cold x.tape)
    (color : B.side = palette n x.cold)
    (sync : Synced emb B D c ρ π (palette n x.lit))
    (high : Columns.Carries (orderTag n x.upper) 0 c)
    (len : x.upper.1 = c.nodes) :
    Draft x.raw x.orders x.lit x.cold emb B B.axis (skeleton Γ) start x.upper x.tape Δ c D ρ π := by
  have v := u.manifest h p
  refine ⟨Folio.bound s d v h.stored.link.label y hi lo ch cl u.below h.reach color,rfl,
    v,?_,sync,fun _ => rfl,high,len⟩
  simpa only [skeleton,shadow_nodes] using u.zone

end NR53.Wedge.Spin.Deferred.Nested
