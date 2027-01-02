import NR15.Boat.Basis

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Boat

open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset NR53.Skew Wedge Wedge.Spin Phys Front Branched
open NR15.Root.High NR15.Log NR15.Flag.Aux
open NR53.Phys.Reader NR53.Repair.Actual.Middle NR53.Branched.Rescan.Renew
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n d p r k m l w : ℕ} [NeZero n]
  {i j : Fin n} {G A C D : Matrix (Fin n) (Fin n) F} {c : Mem F} {op : Sparse.Diagonal F}
  {Z : ℕ → Fin n → F} {π : Table F} {X : Set (Fin n)}
  {S : Selection r} {t : Layout p S n} {τ : Reprice.Task (Ordinary.Name p S) n}
  {x : Tableau F} {f : Replace.Packet F} {z : Cabinet F}


theorem paired (h : BasisMove t G) :
    Internal (fun i => i ∈ Set.range t.leg) G := by
  intro i j b
  rcases h.group i j b with rfl|⟨k,e,f,rfl,rfl⟩
  · rfl
  exact propext (iff_of_true ⟨_,rfl⟩ ⟨_,rfl⟩)

theorem supported (q : Internal (fun i => i ∈ X) G) (p : i ∈ X)
    (g : G⁻¹ i j ≠ 0) : j ∈ X := (internal_inverse q i j g) ▸ p

theorem stays (q : Internal (fun i => i ∈ X) G)
    (s : Supported π Z X) :
    Supported π (Courier.change G ∘ Z) X := by
  intro k b i a
  obtain ⟨j,u,v⟩ := Courier.witness a
  exact supported q (s k b j u) v

theorem status (u : IsUnit G) (b : Transmit.Block d G) (v : Internal (fun i => i ∈ X) G)
    (a : ∀ i, Line op G i) (e : ∀ i ∈ X, c i.val = 0) :
    Courier.Status G c X d op := by
  refine ⟨u,?_,fun i => line b (a i)⟩
  intro i r j g
  exact ⟨e j (supported v r g),(exclusive (b.inv u) g).symm⟩


end NR15.Boat
