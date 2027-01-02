import NR15.Tier.SrLoc

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Small.Screen
open NR53 Finset Matrix NR53.Skew NR53.Skew.Hubs NR53.Wedge
open NR53.Phys NR53.Front NR53.Front.Look NR53.Phys.Uncut
variable {F : Type} [Field F] [DecidableEq F] {n a m : ℕ}
  {I : Type*} {T : I → ℝ} {z y : Cabinet F} {f g : Grid F}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)}
  {A C : Matrix (Fin n) (Fin n) F}
  {M : (Fin n → F) →ₗ[F] (Fin n → F)} {root : Fin n → Fin n}
  {w : Look R z P}
open NR53.Repair NR53.Repair.Actual
variable {c d : Command F} {u : Mem F} {x : Fin n → F} {k : ℕ}
variable {K L G : Matrix (Fin n) (Fin n) F} {price delay : Fin n → ℤ}
  {α t : ℤ} {color : Fin n → Bool} {W : (Fin n → F) →ₗ[F] (Fin n → F)}
  {s : Bundle F} {probe : ℕ → Fin n → F}
open NR53.Wedge.Spin NR53.Phys.Reader NR53.Branched NR53.Branched.Refill
variable {V X Y : Type} [Fintype V] [Fintype X] {pivot : Fin n}
  {times : V → ℤ} {arm : V → Fin n → F} {τ : Reprice.Task X n}
  {q r₀ : Fin n → Y} {π p : Fin n → ℤ} {κ : Replace.Packet F}
  {β : Spin.Structure (Fin n)} {labels : Mem ℕ} {fees : Mem ℤ}
variable {Q : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {H₀ : Form F (Fin n → F)} {g₀ : Fin n → Fin n} {G₀ : Fin n → FamilyOut F (Fin n)}
  {file : Refill.File F} {budget : ℕ}

set_option maxHeartbeats 1450000 in
theorem precise_start (e : ChildrenAt τ q a κ β K G M W π p price color)
    (h : Formation q pivot price delay times color arm K) (w : Joining q r₀ pivot K arm)
    (lab : ∀ i, labels i.val = (Recording.label τ i).val)
    (prices : ∀ i, π i = fees i.val)
    (src : ∀ i : Fin n, u i.val = (G *ᵥ center pivot arm) i)
    (lim : ∀ i, delay i ≤ (budget:ℤ)) :
    ∃ y : Refill.File F, y.width = n ∧ Started τ r₀ a pivot price delay K G arm W color κ π p labels fees u budget (localInput y u (price pivot) budget) := by
  have b := e.corrected h
  obtain ⟨T,A₀,H₀,k,v,l,o,_,u'⟩ := b.saved
  obtain ⟨γ,T',g,G₀,t,j⟩ := short_page k b.size o b.pairs e.toll lab prices
  let y := page n a labels fees κ (short n a κ (forestForm H₀ A₀))
  have m : PageProof y τ false β T A₀ H₀ (Uncut.change (adjusted pivot delay K arm) W)
      (transport G (adjusted pivot delay K arm)) π p g G₀ := by
    refine ⟨rfl,e.rows,b.full,k.taped.built,o,l,read_short (k.routes b.size o).2,u',?_,γ,T',t,?_⟩
    · rw [v,e.link.change]
    rw [u'] at j
    exact j
  have init := e.activate h m v rfl src lim
  obtain ⟨stable,roots⟩ := e.preserve h w m rfl src budget
  refine ⟨y,rfl,?_,init,awake e h m v rfl src lim,
    stable,roots,local_paint _ _ _ _ _,bounded,rfl,rfl⟩
  refine ⟨skim_input _ _ _ _ _ _ _ _ _,m.price_eq _ _ _,
    e.finish h w init stable roots (local_paint _ _ _ _ _),
    init.burden h.joined m.size (m.leaf_eq _ _ _),?_⟩
  intro grid base pos view num
  have d₀ : Restitch.Numbered y n base := numbered_blocks num
  obtain ⟨order,beg⟩ := m.ranking lab d₀ prices (open_short k b.size o) b.size b.pairs u (price pivot) budget
  exact e.prepare h m rfl src view pos d₀ order beg

namespace Dual
variable {r : Route F n Y} {o l : ℕ} {init : Fin n → ℤ}

theorem precise (h : Segment r color o l pivot) (w : Point τ r a color init o κ π p G) :
    ∃ z, Laid τ r o l pivot a color κ π p G z ∧
      ∀ i, n ≤ i → z.2 i = blankPile F := by
  obtain ⟨β,M,e⟩ := w.table
  have v := e.replace (only_inside (joins h).merge)
  obtain ⟨y,d,b⟩ := Screen.precise_start v h.formation (joins h)
    (fun i => pad_axis _ _ i : ∀ i : Fin n, stamp τ i.val = (Recording.label τ i).val)
    (fun i => (pad_axis _ _ i).symm : ∀ i : Fin n, π i = padAxes π 0 i.val)
    (fun i => pad_axis _ _ i : ∀ i : Fin n, padAxes (G *ᵥ ray r o l pivot) 0 i.val =
      (G *ᵥ ray r o l pivot) i) (r.deadline _ _)
  exact ⟨_,b,fun i u => tab_out (blankPile F) (fun j => (y.line j).2.2) (d.trans_le u)⟩

end Dual
end NR15.Small.Screen
