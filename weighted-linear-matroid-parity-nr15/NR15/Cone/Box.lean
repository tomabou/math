import NR15.Cone.Order
import NR15.Cedar.Station
import NR53.ResetValid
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
local notation "Y₀" => (refolded (copy R) S₀).1

theorem crop_map (z₀ : Placed ν₀ a e (copy R).1 (copy R).2.1 (copy R).2.2)
    (arc : Archived a α q R.2.1 true R.2.2) :
    Maps e R.2.2 (Y₀).tape ∧ ∀ k < (Y₀).count, ∀ i ∈ Old.area m (Y₀).tape k, e i ∈ α.zone := by
  have f : Crop.Slots e (orderTag n R.2.2) (orderTag m (Y₀).tape) := z₀.assigned.slots
  have g := z₀.maps.includes arc.sites
  obtain ⟨_,_,_,p₀,_⟩ := arc.stored
  have v := p₀.taped.span
  rw [Nat.zero_add,← arc.length] at v
  have u : ∀ k < R.2.2.1, Old.area n R.2.2 k ⊆ Set.range e :=
    fun k d i y => g (v.inside k (Nat.zero_le _) d i y)
  have a₀ : Maps e R.2.2 (Y₀).tape := ⟨f,u,legal p₀ arc.length⟩
  refine ⟨a₀,fun k d i y => ?_⟩
  have d' := d.trans_eq a₀.size
  exact v.inside k (Nat.zero_le _) d' _ ((f.zone k d' _).mp y)

theorem fees (z₀ : Placed ν₀ a e (copy R).1 (copy R).2.1 (copy R).2.2)
    (arc : Archived a α q R.2.1 true R.2.2) :
    ∀ i, e i ∈ α.zone → (Y₀).table.2 i.val = leafFees n R.2.1 (e i) := by
  let x := (copy R).1
  intro i h
  have v : i ∈ realm ν₀ := by
    rw [← z₀.maps.real]
    rw [arc.sites.zone] at h
    exact h
  have r' : (package (copy R)).1.width = m := z₀.assigned.size
  have p₁ := fees_read (x:=(package (copy R)).1) z₀.mark r'
  change leafFees m (cleanFile (package (copy R)).1 (copy R).2.2).table i = _
  rw [p₁,maskFee,ite_eq_right (real_active ν₀ v)]
  change leafFees m x.table i = _
  rw [show leafFees m x.table = _ from z₀.assigned.fees]
  rfl

theorem clipped [NeZero n] [NeZero m]
    (z₀ : Placed ν₀ a e (copy R).1 (copy R).2.1 (copy R).2.2)
    (arc : Archived a α q R.2.1 true R.2.2)
    (b : Played (orderTag n R.2.2) α.zone (leafFees n R.2.1))
    (s : Sorted n R.2.2)
    (bits : ∀ i ∈ α.zone, ¬μ i → (R.2.1.1.2.1 i.val = true ↔ i.val < d))
    (z : ∀ i, μ (e i) → φ i) (u : Pine.Separate n R.2.2 μ)
    (v : ∀ k < (Y₀).count, Narrow Y₀ m k) :
    Pine.Condition m Y₀ φ ∧ Pine.Separate m (Y₀).tape φ := by
  obtain ⟨w₀,h₀⟩ := crop_map (S₀:=S₀) z₀ arc
  have a' (k) (h : k < (Y₀).count) (c : Pine.Calm φ (Old.area m (Y₀).tape k)) :
      StrictMonoOn e (Old.area m (Y₀).tape k) := by
    apply order_on (r:=R.1.size) (w:=R.1.includeAt) (d:=d) z₀.assigned
    intro i y
    exact bits _ (h₀ _ h _ y) (mt (z i) (c i y))
  refine ⟨⟨w₀.live,w₀.shape s,fun k h t => w₀.prior s (a' k h t),?_⟩,w₀.separate u z⟩
  exact fun k h t => ⟨wins b w₀ (z₀.maps.includes arc.sites) (fees z₀ arc) h (a' k h t),v k h⟩


end NR15.Cone
