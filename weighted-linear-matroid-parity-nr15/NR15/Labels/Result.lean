import NR15.Labels.BasisMove

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Labels

open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Branched NR53.Skew Finset
open scoped symmDiff
variable {F : Type} [Field F] {n r p h : ℕ} {S T : Selection r} {A : Mat F r p}
  {L : Prices r h} {c w : Fin p → ℤ} {J K U V : Selection p} {a : Layout p S n}
  {π ρ q s : Fin n → ℤ} {α β : Spin.Structure (Fin n)}
  {P : FamilyOut F (Fin n)} {b : Bool} {X Y : List (Fin n)}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {M N C : Matrix (Fin n) (Fin n) F} {H : Form F (Fin n → F)}
variable [DecidableEq F]
variable {κ : Archive F (Fin n)}
open NR53.Repair NR53.Repair.Actual.Forest
variable {G : Matrix (Fin n) (Fin n) F}

theorem pivot (v : BaseForm A J S a M) (k : Tight A w L J S K T)
    (q : Rates a J w L ρ) (y : Principal (a.used (J ∆ K) T).reverse M N) :
    Principal (a.used (J ∆ K) T) M N ∧ BaseForm A K T (a.restrict k.sub) N ∧
    Rates (a.restrict k.sub) K w L (twist (a.used (J ∆ K) T) ρ) := by
  obtain ⟨Z,d,x,u⟩ := v.pivot q k
  have ye := y.unique d
  rw [ye] at y ⊢
  have t : Height.Feasible M (a.used (J ∆ K) T) :=
    (physical v k.sub (List.Perm.refl _)).mpr
      (by rw [symmDiff_symmDiff_cancel_left];exact k.basis)
  have m : Regular (corner M (a.used (J ∆ K) T).reverse) := by
    rw [Layout.corners]
    simp only [List.mem_reverse]
    exact (Layout.corners ..).mp t.2
  exact ⟨(y.reorder v.alt (List.nodup_reverse.mpr t.1) m (List.reverse_perm _)).2,x,u⟩

/-- Simultaneous upper bound on excess overlap for the actually stored
postorder. The full pivoted board retains the consumed singleton rows
as proof witnesses until the resulting prices are read. -/
theorem result (f : NR53.Feasible A (markedCost c J) L J S)
    (u : Root.NoNeutral A (markedCost c J) L J S)
    (v : BaseForm A J S a M) (k : Tight A (markedCost c J) L J S K T)
    (r : Rates a J (markedCost c J) L ρ)
    (y : Principal (a.used (J ∆ K) T).reverse M N)
    (x : BasisMove a G) (d : Aligned a α)
    (e : Kept κ.Known b 0 α π q s P B)
    (o : ∀ i, s i % 2 = 1) (w : Blank α H) (l : Legal q s H)
    (m : Spin.physical (forestForm H B) = transport G N)
    (z : ∀ i ∈ a.cuts T, q i = twist (a.used (J ∆ K) T) ρ i)
    (fees : Rates (a.restrict k.sub) K (markedCost c K) L π)
    (a₁ : κ.count = α.nodes) :
    ∃ X, X.Perm (a.order (J ∆ K)) ∧ Height.Limited κ α X (56*((J ∆ K).card:ℤ)+8) := by
  obtain ⟨p₁,b₁,r₁⟩ := pivot v k r y
  have t := e.clean.built
  obtain ⟨X,j,j'⟩ := ordered d t (J ∆ K)
  have g : Exchange A L c a J K T M N := ⟨f,u,v,k,p₁⟩
  have h : BasisMove (a.restrict k.sub) G := ⟨x.unit,x.group⟩
  exact ⟨X,j',bound g ⟨k.sub,h.base b₁,r₁,fees,inverted r z,equivalent d t x N T⟩
    d e a₁ o w l m j j'⟩


end NR15.Labels
