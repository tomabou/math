import NR53.RestitchFinal
import NR53.RestitchProject

/-! Restrict the actual permutation of the original axes and renumber it by one counting sort. The only order available to the next move is built by these scans. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Restart
open Matrix Finset Skew Skew.Hubs Wedge Front Phys Refill
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m d o r p h : ℕ}
  {A : Mat F r p} {w : Fin p → ℤ} {J K : Selection p}
  {S T : Selection r} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) m}
  {a : Layout p S n} {e : Fin m ↪ Fin n} {V : Selection p}
  {i j k : Fin n} {x : Shrink F}
  {C B : Matrix (Fin n) (Fin n) F} {H D₀ : Form F (Fin n → F)}
  {f g : Fin n → Fin n} {π s q t : Fin n → ℤ}
  {P₀ Q₀ : FamilyOut F (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α β : Spin.Structure (Fin n)}
  {G R₀ : Fin n → FamilyOut F (Fin n)}
  {l : Ordinary.Answer} {v : Addr}

variable {side₀ : Fin n → Bool} {γ : Spin.Structure (Fin m)}
  {y : Package F} {M : Form F (Fin m → F)} {A₂ : Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
  {P₂ : FamilyOut F (Fin m)} {c : Mem F} {root : Mem ℕ}
open Spin.Crop

variable {z : Request F} {f₀ : Ordinary.Name p S × Bool ↪ Fin n}

open Nested Restitch

def footage (n : ℕ) (x : Shrink F) : Heavy.Input := ((x.count,n),masksOf x.2.2)

def inherited (n : ℕ) (x : Shrink F) : Mem ℕ :=
  tab 0 x.width fun i => (Heavy.run (footage n x)).2.1 (x.label i)

def newOrder (n : ℕ) (x : Shrink F) :=
  (Seats.arrange x.width n (inherited n x)).2.1

def serial (z : Request F) := newOrder z.1.size (copy z).1

namespace Placed
variable (z₀ : Placed τ a e x v c)
include z₀

theorem inherited_at (i : Fin m) :
    inherited n x i.val = archived (orderTag n x.2.2) e x.count i := by
  have w : i.val < x.width := i.isLt.trans_eq z₀.assigned.size.symm
  rw [inherited,tab_in _ _ w]
  change (Heavy.run (footage n x)).2.1 (x.1.2.1 i.val) = _
  rw [z₀.assigned.label]
  rfl

theorem small_keys : ∀ i < m, inherited n x i ≤ n := by
  intro i h
  rw [z₀.inherited_at ⟨i,h⟩]
  exact ((Heavy.order _ _ _).small _ (e ⟨i,h⟩).isLt).le

theorem labels : Look.Numbering m (newOrder n x) ∧
    Respects Set.univ (archived (orderTag n x.2.2) e x.count) (newOrder n x) := by
  have r : x.width = m := z₀.assigned.size
  rw [newOrder,r]
  refine ⟨⟨fun i j h => Fin.ext (Seats.unique z₀.small_keys i.isLt j.isLt h),
    fun i => Seats.bounded z₀.small_keys i.isLt⟩,?_⟩
  intro i _ j _ t
  exact Seats.key_lt z₀.small_keys i.isLt j.isLt
    (by rwa [z₀.inherited_at i,z₀.inherited_at j])

theorem numbered (u : Aligned a α)
    (b : Restitch.Played (orderTag n x.2.2) α.zone (leafFees n x.2.1)) :
    Numbered (clean (arrange x v c)).1 (clean (arrange x v c)).1.width (newOrder n x) := by
  have r : (arrange x v c).1.width = m := z₀.assigned.size
  rw [show (clean (arrange x v c)).1.width = m from r]
  refine ⟨z₀.labels.1,_,b.ordering (e:=e) z₀.assigned.slots (z₀.maps.includes u) ?_,z₀.labels.2⟩
  intro i h
  have y : i ∈ realm τ := by
    rw [← z₀.maps.real]
    rw [u.zone] at h
    exact h
  have p₀ := fees_read (x:=(arrange x v c).1) z₀.mark r
  change leafFees m (cleanFile (arrange x v c).1 c).table i = _
  rw [p₀,maskFee,ite_eq_right (real_active τ y)]
  change leafFees m x.table i = _
  rw [z₀.assigned.fees];rfl

end Placed

theorem Locates.numbered (u : Locates z.1 a f₀)
    (lit : ∀ j, z.2.1.1.2.1 (a.unit j).val = true)
    (gray : ∃ b, ∀ j : ↥S, z.2.1.1.2.1 (f₀ (.inr j,true)).val = b)
    (s : Aligned a α)
    (b : Restitch.Played (orderTag n z.2.2) α.zone (leafFees n z.2.1)) :
    Numbered (clean (package (copy z))).1 (clean (package (copy z))).1.width (serial z) := by
  obtain ⟨m,τ,e,t,_⟩ := u.place lit gray (fun _ => 0) ∅
  rw [serial,u.size]
  exact t.numbered s b

end NR53.Branched.Restart
