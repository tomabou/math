import NR15.Cone.Box
import NR15.Regrade.Index
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Cone

open NR53 NR53.Front NR53.Phys NR53.Phys.Reader NR53.Phys.Reader.Collect NR53.Branched
open NR53.Branched.Refill NR53.Branched.Restart NR53.Wedge NR53.Repair.Actual Old NR15.Canopy
open NR53.Wedge.Spin NR15.Vote
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m d o b r p h : ℕ}
  {A : Mat F r p} {w : Fin p → ℤ} {J K : Selection p}
  {S T : Selection r} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {i j k : Fin n} {x : Tableau F}
  {t : Replace.Packet F} {π s q : Fin n → ℤ}
  {P₀ : FamilyOut F (Fin n)}
  {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α : Spin.Structure (Fin n)}
  {l u : Ordinary.Answer} {v : Addr}
  {z : Depot F} {d₀ : Packing.IndexStack F} {a : Layout p S n}
  {c : Mem F} {e : Fin m ↪ Fin n}
  {y : Refill.File F} {pack : Package F}
open NR15.Cedar NR53.Branched.Restitch
variable {f g : Replace.Packet F} {Z : Set (Fin m)} {G : Set (Fin n)}
  {μ : Fin n → Prop} {φ : Fin m → Prop} {b₀ b₁ : ℕ} {θ : Bool}
  {R : Request F} {ν : Reprice.Task (Ordinary.Name p T) m}
variable {ν₀ : Reprice.Task (Ordinary.Name p S) m} {S₀ : Postorder.Split.Table}
set_option quotPrecheck false


open NR53.Repair.Actual.Middle

theorem store [NeZero m] (h : y.width = m)
    (z : Middle.Proper m (Branched.start (depot y v c) 0))
    (b : Pine.Condition m y φ) (d : Pine.Separate m y.tape φ) :
    Regrade.Indexed m (Branched.start (depot y v c) 0) y.table φ := by
  have p : Pine.FullRecord m y.tape (currentPin m (Branched.start (depot y v c) 0))
      (piles m (Branched.start (depot y v c) 0)) := by
    refine ⟨b.form,fun i => ?_⟩
    rw [← z i]
    exact (Cedar.played h i).symm
  exact ⟨y,p.archive,d,b,fun _ => rfl⟩

theorem legs {a₁ a₂ : Layout p S n} (b : Names a₁ v) (q : Names a₂ v) (i : Fin p × Bool) :
    a₁.leg i = a₂.leg i := by
  rcases i with ⟨i,_|_⟩
  · exact Fin.ext ((b.tip i).symm.trans (q.tip i))
  · exact Fin.ext ((b.other i).symm.trans (q.other i))

local notation "Y₀" => (refolded (copy R) S₀).1

set_option maxHeartbeats 1200000 in
theorem box [NeZero n] [NeZero m]
    (z₀ : Placed ν₀ a e (copy R).1 (copy R).2.1 (copy R).2.2)
    (arc : Archived a α q R.2.1 true R.2.2)
    (b : Played (orderTag n R.2.2) α.zone (leafFees n R.2.1))
    (s : Sorted n R.2.2)
    (bits : ∀ i ∈ α.zone, ¬μ i → (R.2.1.1.2.1 i.val = true ↔ i.val < d))
    (z : ∀ i, μ (e i) → φ i) (u₀ : Pine.Separate n R.2.2 μ)
    (a₀ : Rebuilt A w L J S l (refolded (copy R) S₀))
    (v₀ : Middle.Proper m (Branched.start (convert (refolded (copy R) S₀)).1 0)) :
    Regrade.Indexed m (Branched.start (convert (refolded (copy R) S₀)).1 0)
      (convert (refolded (copy R) S₀)).2.1 φ := by
  have w₀ : (Y₀).width = m := z₀.assigned.size
  obtain ⟨a,g⟩ := clipped (S₀:=S₀) z₀ arc b s bits z u₀ (fresh_bound a₀ w₀)
  exact store (v:=(copy R).2.1) (c:=(copy R).2.2) w₀ v₀ a g


end NR15.Cone
