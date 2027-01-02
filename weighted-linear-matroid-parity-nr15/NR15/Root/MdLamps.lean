import NR15.Root.MdPlanSize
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

variable {O : V → FamilyOut F (Fin n)} {k : ℕ} {δ : ℤ} {η : Fin n → ℤ}
  {f : Fin n → Fin n → Prop} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r p h : ℕ} {J V₀ : Selection p} {S S' : Selection r} {a : Layout p S n} 
  {A : Mat F r p} {w : Fin p → ℤ} {L : Prices r h}


open Replace.Adaptive
open scoped Classical
variable {Δ : Finset (Fin n)} {y : Ext F (Fin n → F)}


variable {n₀ : Notice F} {x₁ : Agenda.Files} {base : V → ℕ} {ω κ : Replace.Packet F}
  {f j : Mem Bool} {σ : Fin n → Bool} {c₀ c₁ : Call F} {x' y' : Grid F}
  {u : ℕ} {Z₀ : List (Fin n)} {H₀ : Form F (Fin n → F)}



open NR15.Root.Weave NR53.Phys NR53.Repair.Actual
variable {s₁ s₀ s' : Fin n → Bool} {g₁ : V} {o : ℕ}


variable [NeZero n] {ν : Replace.Packet F} {x : Grid F}
open Agenda
open NR15.Root.Slice NR15
variable {N₂ H₂ b₀ t₁ t₂ : ℕ}
variable (v : Paints x₁ f j κ ω ν B D Δ s')
include v

variable (g₀ : Colors n₀ x₁ f j B D base Γ κ ω ν Δ s' c ρ π π₀ H u σ)
omit v
include g₀
open Cut
variable {y₂ : Size} {A₁ A₂ : ℕ}

open NR15.Root.Rank

theorem Colors.lit :
    lights s' = lights (Bands.colors n f) := by
  apply Int.ofNat_inj.mp
  rw [← dark_lights,← dark_lights]
  refine sets_agree _ ?_ g₀.agrees ?_
  · intro i _ off
    have s : i ∉ c.hidden := by
      intro y
      obtain ⟨g,z⟩ := g₀.maps.sync.all _ y
      exact off g z
    have y : i ∉ Δ := fun a => s (g₀.source _ a)
    rw [g₀.hue];simp only [onSide,blend,s,y,mem_coe,ite_false];rfl
  intro g _ _ _
  exact Set.subset_univ _

theorem Colors.modest (h : Modest n H₂ (Bands.colors n f)) : Modest n H₂ s' := by
  constructor
  rw [g₀.lit]
  exact h.bound

omit g₀ in
theorem Silent.sites_iff {μ : Archive F (Fin n)} {start : V → ℕ}
    {time : V → ℤ} {cards : V → Ticket F n}
    (a : Silent μ θ π χ Γ start time cards o c S₀ Q A₀) :
    c.Site l β ↔ ∃ g ∈ S₀, (Γ g).Site l β := by
  induction a with
  | void => simp [Upper.Site]
  | chosen g => simp [Upper.Site]
  | merge _ _ _ _ e h =>
    rw [Upper.Site,e,h]
    simp only [mem_union]
    grind

omit g₀ in
theorem Silent.hidden_iff {μ : Archive F (Fin n)} {start : V → ℕ}
    {time : V → ℤ} {cards : V → Ticket F n}
    (a : Silent μ θ π χ Γ start time cards o c S₀ Q A₀) (i : Fin n) :
    i ∈ c.hidden ↔ ∃ g ∈ S₀, i ∈ (Γ g).hidden := by
  induction a with
  | void => simp [Upper.hidden]
  | chosen g => simp [Upper.hidden]
  | merge _ _ _ _ e h =>
    rw [Upper.hidden,Set.mem_union,e,h]
    simp only [mem_union]
    grind

omit g₀ in
theorem Silent.covering {μ : Archive F (Fin n)} {start : V → ℕ}
    {time : V → ℤ} {cards : V → Ticket F n}
    (a : Silent μ θ π χ Γ start time cards o c univ Q A₀) : Covers Γ c :=
  ⟨fun _ _ => a.sites_iff.trans (by simp),fun i => (a.hidden_iff i).trans (by simp)⟩

theorem Colors.anchored
    (cov : Covers Γ d) (cov₁ : Covers Γ a₁)
    (z : ∀ g, (Γ g).zone = B.area g)
    (p : d.Changed θ φ Y)
    (q : ∀ i, i ∈ Y ↔ i ∈ Δ)
    (y : Anchored N₂ H₂ b₀ a₁ θ (Bands.colors n j)) :
    Anchored N₂ H₂ b₀ d φ s' := by
  have m : Anchored N₂ H₂ b₀ d θ (Bands.colors n j) :=
    fun l α h => y ((cov₁.site _ _).mpr ((cov.site _ _).mp h))
  have u := m.flip p (W:=[]) (by simp)
  rw [List.append_nil] at u
  have i₀ := cov.below z g₀.maps.sync
  have t (i) (e : i ∈ d.hidden) : s' i = switched (Bands.colors n j) Y i := by
    have m := congrFun g₀.hue i
    rw [g₀.maps.side] at m
    simp only [blend,i₀ e,ite_true,Function.Embedding.refl_apply,onSide,mem_coe] at m
    have r : signs s' i = signs (switched (Bands.colors n j) Y) i := by
      simp only [switched_sign,twist,q,m];rfl
    cases u : s' i <;> cases v : switched (Bands.colors n j) Y i <;>
      simp [signs,u,v] at r ⊢
  intro l β e i h
  have r := u e i h
  obtain ⟨_,_,k,v,p⟩ := e.changed p
  have f : φ i ∈ β.zone := (p i h).2.1.symm ▸ v
  have dark₀ : dark s' β.zone = dark (switched (Bands.colors n j) Y) β.zone := by
    apply sum_congr rfl
    intro k _
    by_cases y : k ∈ β.zone
    · rw [t k (e.below y)]
    simp [y]
  unfold sizeAt at r ⊢
  rwa [dark₀,show signs s' (φ i) = signs (switched (Bands.colors n j) Y) (φ i) by
    simp only [signs,t _ (e.below f)]]

open NR15.Root.Tilt NR15.Root.Pivot NR53.Phys.Reader NR15.Root.Needles

omit g₀ in
theorem concise_packed {n₂ a b M : ℕ} {x₀ : NR15.Root.Mid.Shelf F}
    {D₀ : Postorder.Split.Table} {p₀ : Mem ℕ} {X : Grid F}
    (v : StoredRoll n n₂ H₂ a b M x₀ X D₀ p₀ c ρ θ π τ σ Q A₀ H) :
    x₀.old.1 ≤ 2*(2*n+1) :=
  concise x₀.old σ c ⟨_,_,_,_,_,v.ok.tape⟩ v.ok.length v.tray.short

omit g₀ in
theorem seen_packed {n₂ a b M : ℕ} {x₀ : NR15.Root.Mid.Shelf F}
    {D₀ : Postorder.Split.Table} {p₀ : Mem ℕ} {X : Grid F}
    (v : StoredRoll n n₂ H₂ a b M x₀ X D₀ p₀ c ρ θ π τ σ Q A₀ H) :
    NR15.Root.Mid.Shelf.Seen x₀ (NR15.Root.Pivot.view (wheel x₀ X D₀ p₀) n₂ H₂ a b M)
      c ρ θ π τ σ Q A₀ H := by
  have wz := v.ok.width
  subst n
  have y := v.tray.permit
  have u := y.latter (e:=false) (K:=Spin.physical (forestForm H A₀)) v.lined
  have p := y.toLayout.viewAll_ok v.ok.values.alt u
  change NR15.Root.Slice.ContactsAt x₀.old (Bands.colors x₀.width x₀.board.2.1) _
    (NR15.Root.Pivot.view (wheel x₀ X D₀ p₀) n₂ H₂ a b M) at p
  rw [v.tray.tint] at p
  exact NR15.Root.Slice.ContactsAt.seen v.tray.bound.toRaw p v.ok


end NR53.Wedge.Spin.Deferred.Nested
