import NR53.RestitchAfter

/-! The post-exchange dictionary has the inheritance condition on every active part. Inactive unit pairs have empty piles. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Restart
open Matrix Finset Skew Skew.Hubs Wedge Front Phys Refill
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m d o b r p h : ℕ}
  {A : Mat F r p} {w : Fin p → ℤ} {J K : Selection p}
  {S T : Selection r} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {i j k : Fin n} {x : Refill.File F}
  {C B : Matrix (Fin n) (Fin n) F} {H D₀ : Form F (Fin n → F)}
  {f g : Fin n → Fin n} {π s q t : Fin n → ℤ}
  {P₀ Q₀ : FamilyOut F (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α β : Spin.Structure (Fin n)}
  {G R₀ : Fin n → FamilyOut F (Fin n)}
  {l : Ordinary.Answer} {v : Addr}

open Packing
variable {y : Package F}
namespace Supports
variable (a : Supports A w L J S l τ y α q P₀ A₀ H)
include a

theorem bands (priority : Restitch.Priority y.1 n) :
    Bands.Ordered y.1.width (start (convert y).1 0) := by
  obtain ⟨f,G,u⟩ := a.full
  obtain ⟨g,Q,b⟩ := a.station priority
  have agree (i) (m : i ∈ α.zone) : g i = f i :=
    (b.live m).pin.symm.trans (u.live i).pin
  rw [a.size]
  intro i
  change Bands.Tree (side (small n y.1.rows))
    (piles n (start (depot y.1 y.2.1 y.2.2) 0))
    {k | currentPin n (start (depot y.1 y.2.1 y.2.2) 0) k =
      currentPin n (start (depot y.1 y.2.1 y.2.2) 0) i}
    (currentPin n (start (depot y.1 y.2.1 y.2.2) 0) i)
  rw [side_eq,u.decode,(u.reading a.marks a.uniform).1]
  have same {j} (r : f j = f i) : j ∈ α.zone ↔ i ∈ α.zone := by
    rw [a.area,u.active_iff,u.active_iff,r]
  by_cases e : i ∈ α.zone
  · have c : f i ∈ centers g α.zone := by rw [← agree _ e];exact b.split.inside _ e
    have eq : {k | f k = f i} = Reader.part g (f i) := by
      ext j
      constructor
      · intro t
        exact (agree j ((same t).mpr e)).trans t
      · intro t
        exact (agree j (b.split.closed c t)).symm.trans t
    rw [eq]
    exact (b.part _ c).bands
  refine Bands.Tree.flat (u.fixed i) (u.part _ (u.fixed i)).thin.small ?_
  intro k m
  have r : k ∉ realm τ := by rw [← a.area];exact mt (same m).mp e
  rw [u.external_pile r]
  rfl

end Supports

theorem Rebuilt.attach_bands (b : Rebuilt A w L J S l y)
    (g : Restitch.Priority y.1 y.1.width) :
    Bands.Ordered (attach p y).1.1.1.1.1.1.1 (start (attach p y).1.1 0) := by
  obtain ⟨_,_,_,_,_,_,_,k⟩ := b
  rw [k.size] at g
  exact k.bands g

end NR53.Branched.Restart
