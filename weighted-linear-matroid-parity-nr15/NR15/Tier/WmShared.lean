import NR15.Tier.WmGauge
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Radius
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Old
open Matrix Finset Skew Wedge Phys Front Classical
variable {F Y : Type} [Field F] {n : ℕ} {i j s : Fin n}
  {o k m : ℕ} {K C D J : Matrix (Fin n) (Fin n) F}
  {W M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {color : Fin n → Bool} {x : Fin n → F} {P d : Fin n → ℤ}
variable {u : Route F n Y}
open Wedge.Spin Phys.Reader Branched Phys.Reader.Collect.ByOwner
variable {X : Type} [Fintype X] {τ : Reprice.Task X n} [DecidableEq F]
  {π p σ : Fin n → ℤ} {κ : Replace.Packet F} {β : Spin.Structure (Fin n)}
  {T : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r : Bool} {root : Fin n → Fin n}
variable {y : Refill.File F} {L : Set (Fin n)} {l : ℤ}
  {H₀ : Form F (Fin n → F)} {labels : Mem ℕ} {fees : Mem ℤ}

variable {α γ : Spin.Structure (Fin n)} {T' : FamilyOut F (Fin n)}
  {B₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {π' p' σ' : Fin n → ℤ} {chk : Check F (Fin n)} {Y₀ : Set (Fin n)}
  {F₀ : Form F (Fin n → F)} {G : Matrix (Fin n) (Fin n) F}



open Gauge
variable [NeZero n] {κ' : Replace.Packet F} {r' : Bool} {C' : Matrix (Fin n) (Fin n) F}


theorem gauge_shared (a : Footprint r κ α (Recording.label τ) π p σ J C W)
    (v : Footprint r' κ' β (Recording.label τ) π' p' σ' (Repair.transport G J) C' M)
    (h : PairMap τ G) (d : Window p p' D l)
    (u : Pulls D M (relabel W G)) (z : 0 ≤ l)
    (q : Recording.label τ i ≠ Recording.label τ j) :
    |shared κ i j 0 κ.1 - shared κ' i j 0 κ'.1| ≤ l := by
  obtain ⟨T,A₀,H₀,f,m,c,_,_,e⟩ := a.saved
  obtain ⟨T',B₀,F₀,g,t,s,_,_,k⟩ := v.saved
  have g₁ := (Phys.Reader.binary τ)
  have b (L) (r : Complete (Recording.label τ) L) : |radius L α - radius L β| ≤ 2*l := by
    refine gauge_distance f.clean.built (old_paired a.pairs r) a.full c
      g.clean.built (old_paired v.pairs r) v.full s ?_ h r d ?_ z
    · rw [e,k]
    rw [t,m];exact u
  obtain ⟨Z,_,w₁,r₁,b₁,y₁⟩ := shared_cut g₁ g.taped v.pairs
    (show i ∈ β.zone by rw [v.full];exact Set.mem_univ _) q
  obtain ⟨L,_,w₂,r₂,b₂,y₂⟩ := shared_cut g₁ f.taped a.pairs
    (show i ∈ α.zone by rw [a.full];exact Set.mem_univ _) q
  have := shared_lower f.taped w₁ r₁
  have := shared_lower g.taped w₂ r₂
  have := abs_le.mp (b _ b₁)
  have := abs_le.mp (b _ b₂)
  rw [a.size,v.size,abs_le]
  omega

end NR15.Radius
