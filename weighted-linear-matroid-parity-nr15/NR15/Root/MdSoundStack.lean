import NR15.Root.MdSoundScore
import NR15.Root.MdSoundClamp
import NR15.Root.MdSoundRead
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested
open Matrix Finset Module Skew
open Wedge.Recover Ledger
variable {V F : Type} [Field F] [DecidableEq F] [Fintype V] [DecidableEq V] {m : ℕ}
variable {r₀ : Bool} {g : V}
  {B : Base V m} {D : V → Act F m} {θ ρ : (Fin m) → (Fin m)} {π₀ π χ τ π₁ χ₂ p₂ s₂ : (Fin m) → ℤ}
  {l : ℤ} {j₀ i₀ : (Fin m)} {H : Form F ((Fin m) → F)}
  {Γ : V → Upper (Fin m)} {U : V → (Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F))} {P : V → Tagged F (Fin m) (Fin m)}
  {l₀ l₁ : List V} {S₀ S₁ : Finset V}
  {c d a₁ a₂ : Upper (Fin m)} {β : Spin.Structure (Fin m)}
  {Q Q' : FamilyOut F (Fin m)}
  {A₀ A₁ G₀ G₁ : Ext F ((Fin m) → F) ≃ₗ[F] Ext F ((Fin m) → F)}

variable {z : Storage B D θ π₀ Γ U P}

open Replace.Adaptive
open scoped Classical
variable {r₃ : Session F (Fin m)} {r₄ : ℕ → ℤ} {Δ : Set (Fin m)} {idx : ℕ}
variable {κ : Archive F (Fin m)} {top : ℕ → ℕ} {bottom : V → ℕ} {time : V → ℤ}
  {o₀ : ℕ} {v₁ : Fin m → F}
  {w₁ w₂ : ℤ}

local notation "Op" => Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)
open NR15.Tier.Track
variable {gate : Set (Fin m) → Prop} {Ξ : Set (Fin m)}

structure Guards (Γ : V → Upper (Fin m)) (gate₀ gate : Set (Fin m) → Prop)
    (Λ Δ Ξ : Set (Fin m)) : Prop where
  below : ∀ L, gate L → Below Γ L
  upper : ∀ L, gate L → (∀ i ∈ L, ∀ g, i ∉ (Γ g).zone) →
    gate₀ L ∧ (∀ i ∈ L, i ∈ Λ ↔ i ∈ Ξ)
  lower : ∀ g, ∀ L ⊆ (Γ g).zone, gate L → ∀ i ∈ L, i ∈ Δ ↔ i ∈ Ξ

open NR15.Root.Weave
variable {gate₀ : Set (Fin m) → Prop} {Λ : Set (Fin m)}
set_option maxHeartbeats 1450000 in
theorem score_offers
    (r : Sources z κ p₂ s₂ H top r₃ r₄ Δ)
    (s : Resonated z bottom time r₃ r₄ Δ)
    (b : Upper.Kept (Resonant gate₀ Λ (Probe κ p₂ s₂ (Spin.physical H))) r₀ o₀ c ρ π τ χ Q A₀)
    (h : Hinged (.refl _) B D c ρ π χ π₀ π₁ χ₂)
    (y : Ledger.Complete (.refl _) B c)
    (link : Guards Γ gate₀ gate Λ Δ Ξ) (broad : Strong c)
    (f : Schedule Γ top bottom time o₀ idx c d S₀) :
    Scored gate Ξ z r₃ r₄ Δ idx c d S₀ π₁ χ₂ τ χ Q A₀ := by
  induction b generalizing idx d S₀ with
  | @real o β ρ π p s P A b =>
    cases f with
    | real t =>
      refine ⟨[],by simp,rfl,?_⟩
      rw [sum_empty,sum_empty,coe_empty]
      have c₀ := b.applyCheck (b:=Probe κ p₂ s₂ (Spin.physical H))
        (fun _ _ _ _ _ _ _ _ _ v => v.1)
      have a := (real_booked (ρ:=θ) (r.real c₀ h.sign ((Fills.real _).closed z y) t)).without
        (gate:=gate)
      exact (a.clamp (gate:=gate) (Ξ:=Ξ) (.inl broad)).adjust h.sign h.sign
        (fun i t => by
          obtain ⟨u,w⟩ := h.ordinary i t (by simp [Upper.hidden])
          exact ⟨u.symm,w.symm,rfl,rfl⟩)
  | cut a b q t _ =>
    cases f with
    | cut m e d => exact Scored.cut s (fun L u v => ⟨link.below L v,link.lower _ L u v⟩) m e d h a b q t
  | @merge o c d ρ π p s P₀ Q₀ A₀ R l k sep x w =>
    cases f with
    | merge f g _ =>
      have a : Ledger.Complete (.refl _) B c := by
        intro i u j t
        exact Or.resolve_right (y i (.inl u) j t)
          (fun a => Set.disjoint_left.mp sep u (d.hidden_subset a))
      have v : Ledger.Complete (.refl _) B d := by
        intro i u j t
        exact Or.resolve_left (y i (.inr u) j t)
          (fun a => Set.disjoint_left.mp sep (c.hidden_subset a) u)
      exact Scored.join f.filled g.filled (x (h.first sep) a broad.1 f)
        (w (h.second sep) v broad.2 g) sep l.clean.build.confined h.odd h.sign
  | @raise o c ρ π p s Q A₀ l j v pin H₀ u a m g t off _ small _ z₀ d ih =>
    cases f with
    | rise f k =>
      refine (ih h.child y broad.1 f).rise h.odd h.sign f.filled y a m t g
        u.clean.build.confined u.clean.build.operator
        (isolated (h:=pin) m off small) (z₀ l a) r d.1 k (link.below _) ?_
      intro pass
      have none (i) (hi : i ∈ c.hidden) : False := by
        obtain ⟨g,w,t⟩ := f.filled.complete hi
        exact link.below _ pass g ((f.filled.subset w).trans c.hidden_subset)
      have va := link.upper _ pass (fun i h j u =>
        none _ (y i h j (by rwa [z.zone] at u)))
      exact echo_swap (d.2 va.1) va.2 (fun i m =>
        (h.ordinary i m (fun u => none _ u)).1.symm)
  | adjust _ o eq ih =>
    exact (ih (h.before o (fun i m => ⟨(eq i m).1,(eq i m).2.2⟩)) y broad f).adjust
      h.odd o f.filled (fun i m => ⟨(eq i m).2.1,(eq i m).2.2.1⟩)

/-! The delayed chain can be evaluated in the fixed order used at the entry of the period. -/
theorem Storage.finishSound (z : Storage B D θ π₀ Γ U P)
    (h : Synced (.refl _) B D c ρ π χ)
    (b : Upper.Kept (Resonant gate₀ Λ κ.Known) r₀ 0 c ρ π τ χ Q A₀)
    (g : FitsInside c.full A₀ (Spin.physical H))
    (o : ∀ i, χ i % 2 = 1) (a : l₀.Nodup) (t : l₀.toFinset = univ)
    (r : Sources z κ π χ H top r₃ r₄ Δ)
    (s : Resonated z bottom time r₃ r₄ Δ)
    (link : Guards Γ gate₀ gate Λ Δ Ξ) (broad : Strong c)
    (f : Schedule Γ top bottom time 0 0 c d S₀) :
      Projected gate Ξ r₃ r₄ Δ 0 Eq P Set.univ d θ c.hidden
        (blend (.refl _) c π₀ π) (blend (.refl _) c B.side χ) τ χ (∑ g, Ledger.amounts B D g)
        (∑ g, Ledger.weights B D g) Q A₀ ((Ledger.chain B U D l₀).trans A₀) := by
  have v := (b.observeSound (fun _ _ => ⟨rfl,rfl⟩) g
    (fun x => ⟨x,fun _ => rfl⟩) (confined_id _ ∅) (Set.empty_disjoint _) κ.first).1
  obtain ⟨l,n,y,u⟩ := score_offers r s v (h.hinged b.clean.build z.odd o π₀)
    (fun i _ g w => (h.hidden i).mpr ⟨g,w⟩) link broad f
  have all := f.filled.all z h
  subst S₀
  have eq := z.reorder n a (fun g => by rw [← List.mem_toFinset,← List.mem_toFinset (l:=l₀),t]; exact congrArg (g ∈ ·) all |>.to_iff)
  rw [all,eq,coe_univ] at u
  exact u


end NR53.Wedge.Spin.Deferred.Nested

