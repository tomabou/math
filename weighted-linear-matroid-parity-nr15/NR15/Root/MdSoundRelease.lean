import NR15.Root.MdSoundIssue
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested
open Matrix Finset Module Skew Branched
open Wedge.Recover Ledger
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
variable {r₃ : Session F (Fin n)} {r₄ : ℕ → ℤ} {Δ : Finset (Fin n)} {y : Ext F (Fin n → F)}

variable {gate₀ gate : Set (Fin n) → Prop} {Λ Ξ : Set (Fin n)}
theorem Scene.issuedSound
    (s : Scene A w L J a c ρ π τ χ Q A₀ M (E.trans (Ledger.chain B U D l₀))
      (blend (.refl _) c η π))
    (data : Saved B θ π₀ Γ U O) (pairs : ∀ g, (Γ g).full.Pairs (mates a))
    (v : Synced (.refl _) B D c ρ π χ) (src : Covers Γ a₁)
    (past : History (mates a) k a₁ θ π₀ B.side E η δ)
    (a' : Fills Γ c d univ)
    (z : Projected gate Ξ r₃ r₄ Δ 0 Eq P Set.univ d θ c.hidden
        (blend (.refl _) c π₀ π) (blend (.refl _) c B.side χ) τ χ (∑ g, Ledger.amounts B D g)
        (∑ g, Ledger.weights B D g) Q A₀ ((Ledger.chain B U D l₀).trans A₀))
    (ev : Every P Set.univ Δ y)
    (nz : vac ((forestForm M A₀).C y) ≠ 0)
    (start : r₃.Start Δ 0 d.zone (blend (.refl _) c π₀ π)) :
    ∃ φ Y p₂ Q₂ C N H K E' η' δ',
      Restored d θ φ c.hidden (blend (.refl _) c π₀ π) (blend (.refl _) c B.side χ)
        τ (∑ g, Ledger.amounts B D g) (∑ g, Ledger.weights B D g) M
        ((Ledger.chain B U D l₀).trans A₀) Y p₂ K ∧
      (∀ i, i ∈ Y ↔ i ∈ Δ) ∧
      Upper.Display true d φ (twist Y (blend (.refl _) c π₀ π)) p₂
        (twist Y (blend (.refl _) c B.side χ)) Q₂ C N ∧
      Upper.Residue d (twist Y (blend (.refl _) c π₀ π))
        (twist Y (blend (.refl _) c B.side χ)) H ∧
      K = H.plus (forestForm N C) ∧
      Upper.Kept (NR15.Tier.Track.Resonant (fun L => gate L ∧ Disjoint L d.hidden) Ξ
          (WrittenAt r₃)) true 0 d φ (twist Y (blend (.refl _) c π₀ π)) p₂
        (twist Y (blend (.refl _) c B.side χ)) Q₂ C ∧
      r₃.Shows d.nodes C ∧ r₃.Balanced 0 d.nodes d.zone p₂ ∧
      Marks r₃ r₄ 0 d.nodes d.zone (twist Y (blend (.refl _) c B.side χ)) ∧
      History (mates a) k d φ (twist Y (blend (.refl _) c π₀ π))
        (twist Y (blend (.refl _) c B.side χ)) E' η' δ' ∧
      Scene A w L (J ∆ project a d Y) a d φ (twist Y (blend (.refl _) c π₀ π)) p₂
        (twist Y (blend (.refl _) c B.side χ)) Q₂ C N E' η' ∧
      account w L (J ∆ project a d Y) S δ' = account w L J S (δ + ∑ g, Ledger.amounts B D g) ∧
      ∀ T, Possible Q τ M (a.removed T) ↔ Possible Q₂ p₂ N (a.removed T) := by
  have o := blend_odd data.odd s.odd (.refl _) c
  have u := a'.oriented s.build.separate s.uniform data.hue (v.hinged s.build data.odd s.odd π₀)
  have out (i : Fin n) (m : i ∉ d.zone) : i ∉ c.hidden :=
    fun t => m (a'.zone ▸ c.hidden_subset t)
  have sp := a'.extend s.space pairs
  have sel : footprint Eq Δ = (Δ : Set (Fin n)) := by ext i; simp [footprint]
  obtain ⟨x,φ,Y,p₂,s₂,Q',A₁,G₀,G₁,X,K,m,r,ds,⟨Q₂,C,N,H,b,k',q,w₀,w₁,w₂,_,ref⟩,marks⟩ :=
    z.issue o (fun i n => blend_ordinary (out i n)) u s.legal ev nz sel start
  have e := m.equal_output r s.legal ref b.legal q
  obtain ⟨E',η',δ',x',y',a₀⟩ := s.released (past.expose src a') sp a'.zone.symm o u
    (fun i m => blend_ordinary (out i m)) r b k' q
  exact ⟨φ,Y,p₂,Q₂,C,N,H,K,E',η',δ',r,ds,b,k',q,w₀,w₁,w₂,marks,x',y',a₀,
    fun T => e _ (fun i m => sp.out T i (mem_toList.mpr m))⟩

end NR53.Wedge.Spin.Deferred.Nested
