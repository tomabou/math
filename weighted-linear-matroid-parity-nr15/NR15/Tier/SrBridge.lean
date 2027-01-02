import NR15.Tier.SrRejoin
import NR15.Tier.SrLinks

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
variable {b : Started τ r₀ a pivot price delay K G arm W color κ π p labels fees u budget z}
  {N : (Fin n → F) →ₗ[F] (Fin n → F)}
open Archive
open NR53.Phys.Reader.Collect

structure Bridge (n : ℕ) (z y : Cabinet F) : Prop where
  row : rows z = rows y
  top : ∀ i : Fin n, pins z i.val = pins y i.val
  links : ∀ i : Fin n, Links (piles n z i) (piles n y i)

theorem Bridge.ordered (v : Bridge n z y) (p : Bands.Ordered n z) : Bands.Ordered n y := by
  have e : currentPin n y = currentPin n z := by
    funext i
    simp only [currentPin,show y.1.1.1.1.2.1 i.val = z.1.1.1.1.2.1 i.val from (v.top i).symm]
  intro i
  change Bands.Tree (side (small n (rows y))) (piles n y) _ _
  rw [← v.row,e]
  exact Links.tree (p i) (fun i _ => v.links i)

theorem Bridge.runs (v : Bridge n z y) :
    Collect.runs n (Roll.layer z) = Collect.runs n (Roll.layer y) := by
  apply sum_congr rfl
  intro i _
  change Pile.streaks (piles n z i) i.val (pins z i.val) = Pile.streaks (piles n y i) _ (pins y i.val)
  rw [v.top,(v.links i).streaks]

theorem bridged (r : rows z = a) (g : thin y =
    localInput (emptyPage n a labels fees κ) u α budget)
    (h : (emptyPage n a labels fees κ).heads = heads n z)
    (d : (emptyPage n a labels fees κ).towers = cap n a z) : Bridge n z y := by
  refine ⟨?_,?_,?_⟩
  · change rows z = rows (thin y)
    rw [g]
    exact r
  · intro i
    change pins z i.val = pins (thin y) i.val
    rw [g]
    change _ = (emptyPage n a labels fees κ).heads i.val
    rw [h,heads,tab_in _ _ i.isLt]
  intro i
  have t : (thin y).2 i.val = canon (Archive.empty F n a) (z.2 i.val) := by
    rw [g]
    change (emptyPage n a labels fees κ).towers i.val = _
    rw [d,cap,tab_in _ _ i.isLt]
  change Links (z.2 i.val) (y.2 i.val)
  refine ⟨?_,?_⟩
  · exact (congrArg (fun h : Pile F => h.2.1) t).symm
  intro j b
  have v := congrArg (fun h : Pile F => (h.2.2 j).2.1) t
  exact ((Links.canonical _ _).pins j b).trans v.symm

end NR15.Small.Screen

