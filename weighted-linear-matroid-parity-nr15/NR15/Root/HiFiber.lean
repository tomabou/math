import NR15.Root.HiSprout
import NR15.Root.HiKnots
import NR15.Flag.AuxKeep

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 Finset
open scoped Classical

namespace Twig
open NR53.Phys NR53.Front NR53.Wedge NR53.Skew Matrix NR15.Mast
open NR53.Branched.Rescan.Period NR53.Phys.Reader NR53.Packing
variable {F : Type} [Field F] [DecidableEq F] {n b g t : ℕ}
  {A B C D K : Matrix (Fin n) (Fin n) F} {j i k : Fin n} {L G : Set (Fin n)}
  {r s a : Fin n → Fin n} {h h' : Fin n → Pile F}
  {u v u' v' : Fin n → Fin n → F} {d e : Plate F n}
  {p q z w : Fin n → ℤ} {P Q : FamilyOut F (Fin n)}
  {x y : Cabinet F}
open NR53.Phys.Bands.Level (Sound Own)

theorem keyed (r₀ : Children A r j L d u v) (h₀ : d.Inside q j L P)
    (b : ∀ k ∈ centers d.pin L, Shelf q d.price d.old k (d.cell k) (d.parts k))
    (t : ∀ i ∈ L, TrueDepth (d.old i)) (m : i ∈ L) :
    ∃ x, Within (d.cell (d.pin i)) x ∧ colsMap v x = axis F i :=
  tree_onto (b _ (h₀.child _ m)) (fun _ a => t _ (h₀.subset _ (h₀.child _ m) a))
    (r₀.trees _ (h₀.child _ m)) i rfl

theorem recover_entry (r₀ : Children A r j L d u v) (h₀ : d.Inside q j L P)
    {X Y : Fin n → F} (i₀ : i ∈ L) (k₀ : k ∈ L) (l : d.pin i ≠ d.pin k)
    (e₀ : Within (d.cell (d.pin i)) X) (e₁ : Within (d.cell (d.pin k)) Y)
    (f₀ : colsMap v X = axis F i) (f₁ : colsMap v Y = axis F k) :
    X ⬝ᵥ A *ᵥ Y = d.K i k := by
  have g : X ⬝ᵥ A *ᵥ Y = colsMap v X ⬝ᵥ d.K *ᵥ colsMap v Y := by
    apply e₀.pairing e₁
    intro a p b m
    rw [colsMap_axis,colsMap_axis]
    exact r₀.cross a (h₀.subset _ (h₀.child i i₀) p) b (h₀.subset _ (h₀.child k k₀) m)
      (fun u => l (Eq.trans (Eq.symm p) (u.trans m)))
  rw [g,f₀,f₁,axis_dot]
  exact dot_axis _ _

set_option maxHeartbeats 600000 in
theorem same_entry (r₀ : Children A r j L d u v) (h₀ : d.Inside q j L P)
    (b : ∀ k ∈ centers d.pin L, Shelf q d.price d.old k (d.cell k) (d.parts k))
    (t : ∀ i ∈ L, TrueDepth (d.old i))
    (r₁ : Children B s j L e u' v') (h₁ : e.Inside w j L Q)
    (c : Parallel d e L)
    (a₀ : ∀ i ∈ L, ∀ j ∈ L, A i j = B i j)
    (i₀ : i ∈ L) (k₀ : k ∈ L) : d.K i k = e.K i k := by
  have μ (i : Fin n) (m : i ∈ L) :
      d.cell (d.pin i) = e.cell (e.pin i) ∧
      ∃ x, Within (d.cell (d.pin i)) x ∧ colsMap v x = axis F i ∧ colsMap v' x = axis F i := by
    have p := h₀.child _ m
    obtain ⟨o,r'⟩ := c.zone h₀.subset h₁.subset p
    obtain ⟨x,s₀,f₀⟩ := keyed r₀ h₀ b t m
    refine ⟨by rw [← c.pin _ m,r'],x,s₀,f₀,?_⟩
    have g := r₁.trees _ o
    rw [← r'] at g
    rw [← f₀]
    apply s₀.same
    intro l u
    rw [colsMap_axis,colsMap_axis]
    exact (responses (r₀.trees _ p) g (fun _ y => c.old _ (h₀.subset _ p y)) _ u).symm
  by_cases p₀ : d.pin i = d.pin k
  · rw [h₀.distinct i i₀ k k₀ p₀,h₁.distinct i i₀ k k₀
      ((c.pin i i₀).symm.trans (p₀.trans (c.pin k k₀)))]
  obtain ⟨m₁,x,s₀,f₀,f₂⟩ := μ _ i₀
  obtain ⟨m₂,y,s₁,f₁,f₃⟩ := μ _ k₀
  have p₁ : e.pin i ≠ e.pin k := by rwa [← c.pin i i₀,← c.pin k k₀]
  rw [← recover_entry r₀ h₀ i₀ k₀ p₀ s₀ s₁ f₀ f₁,← recover_entry r₁ h₁ i₀ k₀ p₁
    (m₁ ▸ s₀) (m₂ ▸ s₁) f₂ f₃]
  exact (s₀.widen (h₀.subset _ (h₀.child _ i₀))).local_eq
    (s₁.widen (h₀.subset _ (h₀.child _ k₀))) a₀

end Twig
end NR15.Root.High
