import NR15.Root.MdOpen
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


variable {η : Fin n → ℤ} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {k : ℕ} {δ : ℤ}
variable {r p h : ℕ} {J : Selection p} {S : Selection r} {a : Layout p S n}
  {A : Mat F r p} {w : Fin p → ℤ} {L : Prices r h}
local notation "ops" => (fun g => Ticket.operator (cards g))
local notation "beg" => starter F B

theorem first_free (B : Base V n) :
    ∑ g, Ledger.amounts B (starter F B) g = 0 := by
  refine sum_eq_zero (fun g h => ?_)
  change gap (B.axis g) (B.axis g) (B.price g) = 0
  simp [gap,switch]

theorem reads_bridge (E : Op)
    (u : Upper.Build true c ρ π₁ τ χ Q' A₁)
    (z : Upper.Build true d θ π τ χ Q A₀)
    (y : A₀ = G₀.trans A₁) (M : Form F (Fin n → F)) :
    reads (forestForm M A₁) (E.trans G₀) = reads (forestForm M A₀) E := by
  apply LinearMap.ext
  intro x
  change scalarRow (forestForm M A₁) (G₀ (E x)) = scalarRow (forestForm M A₀) (E x)
  rw [reads_eq u.operator u.confined.one,reads_eq z.operator z.confined.one,y]
  rfl

theorem Locked.closed (z : Locked κ θ π χ Γ slot time cards o c d univ τ Q A₀)
    (h : Freeze Γ time cards π π₁ ρ) (i : Fin n) (b : i ∉ c.hidden) :
    π₁ i = π i :=
  h.cold i (fun g w => b (z.layout.filling.subset (mem_univ g) w))

theorem Locked.blend_old (z : Locked κ θ π χ Γ slot time cards o c d univ τ Q A₀)
    (h : Freeze Γ time cards π π₁ ρ)
    (old : History (mates a) k d θ π χ E η δ) :
    blend (.refl _) c η π₁ = η := by
  funext i
  by_cases t : i ∈ c.hidden
  · exact blend_hidden t
  rw [blend_ordinary t,z.closed h i t]
  apply Eq.symm
  apply old.ordinary_prices
  intro u
  obtain ⟨g,_,w⟩ := (z.layout.filling.hides i).mp u
  exact t (z.layout.filling.subset (mem_univ g) ((Γ g).hidden_subset w))

set_option maxHeartbeats 1200000 in
theorem Scene.suspend
    (s : Scene A w L J a d θ π τ χ Q A₀ M E η)
    (old : History (mates a) k d θ π χ E η δ)
    (z : Locked κ θ π χ Γ slot time cards 0 c d univ τ Q A₀)
    (h₀ : Freeze Γ time cards π π₁ ρ)
    (path : Walk κ μ Γ slot univ 0 d.nodes f)
    (b : f 0 = 0) (l : CutList l₀) :
    ∃ Q' A₁,
      Upper.Kept μ.Known true 0 c ρ π₁ τ χ Q' A₁ ∧
      A₀ = (Ledger.chain z.ledger ops (starter F z.ledger) l₀).trans A₁ ∧
      generatedBy Q = generatedBy Q' ∧
      History (mates a) (k+1) c ρ π₁ χ
        (E.trans (Ledger.chain z.ledger ops (starter F z.ledger) l₀)) η δ ∧
      Scene A w L J a c ρ π₁ τ χ Q' A₁ M
        (E.trans (Ledger.chain z.ledger ops (starter F z.ledger) l₀)) η ∧
      ∀ T, Possible Q τ M (a.removed T) ↔ Possible Q' τ M (a.removed T) := by
  have data := z.saved s.uniform s.odd
  have q := z.active data.fresh h₀ (fun i _ => z.closed h₀ i) s.odd path
  rw [b] at q
  obtain ⟨P,G,j,u,p,n,v,e⟩ := q
  have t := data.fresh.reorder n l.nodup (fun g => by
    simp only [← List.mem_toFinset,v,l.full])
  rw [t] at e
  have g := z.layout
  have hist := History.atop data (fun i => g.descendant_pairs s.space.pairs (mem_univ i))
    (traced F z.ledger) (z.fresh_sync h₀) l.nodup l.full g.filling.covers old
  rw [z.blend_old h₀ old,first_free,add_zero] at hist
  refine ⟨P,G,u,e,p,hist,⟨⟨g.filling.zone.trans s.space.cover,by rw [g.same]; exact s.space.pairs⟩,
    u.clean.build,s.odd,(g.uniform s.uniform).1,s.legal,?_,s.prices,?_⟩,?_⟩
  · intro i r
    rw [z.closed h₀ _ (fun t => r (c.hidden_subset t))]
    exact s.outside i (by rwa [← g.filling.zone])
  · rw [reads_bridge E u.clean.build s.build e]
    exact s.real
  intro T
  exact span_detect (F:=F) (A:=tightSet Q) (Y:=tightSet P) p
    (testAxes (exactForm τ M) (a.removed T))

end NR53.Wedge.Spin.Deferred.Nested
