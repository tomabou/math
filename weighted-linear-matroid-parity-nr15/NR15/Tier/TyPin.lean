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
theorem pinned (e : ChildrenAt τ q a κ β K G M W π p price color)
    (h : Formation q pivot price delay times color arm K) 
    (lab : ∀ i, labels i.val = (Recording.label τ i).val)
    (prices : ∀ i, π i = fees i.val)
    (r : Uncut.thin z = localInput (emptyPage n a labels fees κ) u (price pivot) budget) :
    ∀ i j, currentPin n z i = currentPin n z j → q i = q j := by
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
  have p₁ : currentPin n z = g := by
    have q := m.pin_eq u (price pivot) budget
    have t₀ := skim_input n a labels fees κ (short n a κ (forestForm H₀ A₀)) u
      (price pivot) budget
    have l := congrArg (currentPin n) (r.trans t₀.symm)
    exact l.trans q
  intro i j v
  rw [p₁] at v
  exact e.sub i j ((m.same i j).mp v)

namespace Dual
variable {r : Route F n Y} {o l : ℕ} {init : Fin n → ℤ}

theorem owners (h : Segment r color o l pivot) (w : Point τ r a color init o κ π p G)
    (b : Laid τ r o l pivot a color κ π p G z) :
    ∀ i j, currentPin n z i = currentPin n z j → r.owner o i = r.owner o j := by
  obtain ⟨β,M,e⟩ := w.table
  have v := e.replace (only_inside (joins h).merge)
  exact Screen.pinned v h.formation (fun i => pad_axis _ _ i)
    (fun i => (pad_axis _ _ i).symm) b.run.input

end Dual
end NR15.Small.Screen
