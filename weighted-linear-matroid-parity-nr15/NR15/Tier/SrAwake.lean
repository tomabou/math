import NR15.Tier.SrArrive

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

def Launched (τ : Reprice.Task X n) (pivot : Fin n) (price delay : Fin n → ℤ)
    (K G : Matrix (Fin n) (Fin n) F) (arm : V → Fin n → F)
    (color : Fin n → Bool) (z : Cabinet F) (W : (Fin n → F) →ₗ[F] (Fin n → F)) : Prop :=
  ∃ (U H : Type) (_ : Fintype U) (_ : Fintype H)
    (B : Family F (Fin n) U) (A : Hubs B H) (P₀ : H → FamilyOut F (Fin n)), ∃ M,
    Launch pivot price delay K arm G A z P₀ ∧
    Uncut (Uncut.change (adjusted pivot delay K arm) W) (Recording.label τ) (piles n z)
      (Wedge.home A) B.B (transport G (adjusted pivot delay K arm)) M ∧
    Pulls G M W ∧ Preserves G color (shade n z)

set_option maxHeartbeats 1000000 in
theorem awake (e : ChildrenAt τ q a κ β K G M W π p price color)
    (h : Formation q pivot price delay times color arm K)
    (v : PageProof file τ false β Q A₀ H₀ (Uncut.change (adjusted pivot delay K arm) W)
      (transport G (adjusted pivot delay K arm)) π p g₀ G₀) (m : mat A₀ = M)
    (rows : file.rows = a)
    (src : ∀ i : Fin n, u i.val = (G *ᵥ center pivot arm) i)
    (lim : ∀ i, delay i ≤ (budget:ℤ)) :
    Launched τ pivot price delay K G arm color (localInput file u (price pivot) budget) W := by
  have mon : MonoRow (rowBits n file.rows) (color pivot) (G *ᵥ center pivot arm) := by
    rw [rows];exact e.mono h
  refine ⟨Restart.Tips g₀,Restart.Main g₀,inferInstance,inferInstance,_,
    v.hubs (G *ᵥ center pivot arm),Restart.outputs g₀ G₀,mat A₀,?_,?_,?_,?_⟩
  · refine ⟨v.stacked src ⟨_,mon⟩ (e.source h),fun i j t => h.together _ _ (e.split i j t),
      ?_,e.unit,?_,?_,rfl,rfl,lim⟩
    · rw [v.price_eq];exact e.price
    · intro i j t
      exact h.together _ _ (e.sub i j ((v.same i j).mp (congrArg Subtype.val t)))
    intro i j t
    exact (v.uncut.exterior (fun a => t (Subtype.ext a))).symm
  · rw [v.piles_eq];exact v.uncut
  · rw [m];exact e.link
  rw [local_shade,rows];exact e.sides

end NR15.Small.Screen

