import NR53.InitLabPeriodUnchangedRows
import NR53.PriceTest
import NR53.CropShape
import NR53.PostReturn
import NR53.WagtailMoveContact

/-! The signed row sum changes by twice the total weight of the reversed axes inside the branch. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
section
open Matrix Finset Skew Wedge Spin Spin.Deferred Front Phys Refill Restitch
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m d h o k r : ℕ}
  {i j : Fin n} {x : Refill.File F} {a : Bool} {v : Fast.Ranges} {name tip : Mem ℕ}
  {π s p : Fin n → ℤ} {root ρ ν : Fin n → Fin n} {L : Set (Fin n)}
  {α : Spin.Structure (Fin n)} {X : Upper (Fin n)}
  {P : FamilyOut F (Fin n)} {C : Form F (Fin n → F)}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {ι : Type*} {T : ι → ℝ}
open Packing Ordinary Recovery.Extract Substitute.Pool
variable {S : Selection r} {τ : Reprice.Task (Ordinary.Name m S) n} {b : Addr}
open Phys.Reader Skew.Hubs
variable {β : Spin.Structure (Fin n)} {f : Fin n → Fin n}
    {J : Set (Fin n)} {G : Fin n → FamilyOut F (Fin n)}
    {E : Matrix (Fin n) (Fin n) F} {l : ℤ} {v₀ : Fin n → F}
open Wedge.Recover
variable {M : Mem ℕ} {c : Stock F} {mask : Mem Bool} {u z : Fin n → Pile F}
  {Y : Tagged F (Fin n) (Fin m)} {γ : Fin n → Bool} {W : Finset (Fin n)}
  {l₀ : IndexStack F} {α₀ : Fin n → Fin m → Prop}
variable {len : Mem ℕ} {D t H N : ℕ}
variable {K : Set (Fin n)} {δ : ℝ}
variable {real : Mem ℕ} {y y₀ : Cabinet F}
open Wedge.Spin.Fold
variable {e : Fin n ↪ Fin m} {γ₀ : Fin m → Bool} {L₀ : Set (Fin m)}
  {j₀ : Fin m} {lit : Mem Bool} {κ : Replace.Packet F}
  {xs : List (Slip F (Fin m))} {b₀ : Slip F (Fin m)}
namespace Bound

theorem tally_switch (Z : List (Fin n)) (u : Z.Nodup) (sub : ∀ i ∈ Z, i ∈ L) :
    tally (switched γ Z) L = tally γ L - 2*weight (signs γ) Z := by
  have r : Z.toFinset = L.toFinset.filter (fun i => i ∈ Z) := by
    ext i
    simp [and_iff_right_of_imp (sub i)]
  rw [tally,tally,sum_weight _ _ u,r,Finset.sum_filter,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  by_cases h : i ∈ Z <;> cases a : γ i <;> norm_num [signs,switched,h,a]

theorem tally_bij (g : Set.BijOn e L L₀) (v : ∀ i ∈ L, γ i = γ₀ (e i)) :
    tally γ L = tally γ₀ L₀ := by
  apply Finset.sum_bij (fun i _ => e i)
  · intro i h
    exact Set.mem_toFinset.mpr (g.1 (Set.mem_toFinset.mp h))
  · exact fun i _ k _ f => e.injective f
  · intro i h
    obtain ⟨k,m,rfl⟩ := g.2.2 (Set.mem_toFinset.mp h)
    exact ⟨k,Set.mem_toFinset.mpr m,rfl⟩
  intro i h
  rw [signs,signs,v _ (Set.mem_toFinset.mp h)]

theorem tally_of_local (g : Set.BijOn e L L₀) (a : j ∈ L) (Z : List (Fin m))
    (u : Z.Nodup) (sub : ∀ i ∈ Z, i ∈ L₀)
    (v : ∀ i ∈ L, γ i = switched γ₀ Z (e i))
    (side : signs (switched γ₀ Z) (e j) = signs γ₀ j₀ - weight (signs γ₀) Z) :
    Rebalance e γ L j γ₀ L₀ j₀ := by
  refine ⟨g,?_⟩
  have y : signs γ j = signs (switched γ₀ Z) (e j) := by
    rw [signs,signs,v j a]
  rw [tally_bij g v,tally_switch Z u sub,y,side]
  ring

/-! The new tape retains every old domain and duration. At a selected record the physical pivot is the recorded pivot. -/
theorem next_zone {x₀ : Postorder.Job F} (v : k < x₀.count) (i : Fin x₀.width) :
    (x₀.next (Equiv.refl _)).zone k i ↔ (x₀.archive (Equiv.refl _)).zone k i := by
  change (x₀.newFlags k).2.2.2.2 i.val = true ↔ (x₀.flags k).2.2.2.2 i.val = true
  rw [Postorder.Job.newFlags,tab_in _ _ v]
  simp only [Postorder.Job.actions,tab_in _ _ v]

theorem next_time {x₀ : Postorder.Job F} (v : k < x₀.count) :
    ((x₀.next (Equiv.refl (Fin x₀.width))).flags k).2.2.2.1 = (x₀.flags k).2.2.2.1 := by
  change (x₀.newFlags k).2.2.2.1 = _
  rw [Postorder.Job.newFlags,tab_in _ _ v]
  simp only [Postorder.Job.actions,tab_in _ _ v]

theorem next_key {x₀ : Postorder.Job F} (v : k < x₀.count) :
    ((x₀.next (Equiv.refl (Fin x₀.width))).flags k).1 =
      (x₀.session (Equiv.refl (Fin x₀.width))).address k := by
  change (x₀.newFlags k).1 = _
  rw [Postorder.Job.newFlags,tab_in _ _ v]
  rfl

theorem new_key (r : Selected x n k j) (v : x.pin n (k+1) j = j)
    (q : (x.flags k).1 < n) : (x.flags k).1 = j.val := by
  have e : (x.cell j.val (k+1)).1 = (x.flags k).1 := by
    change (x.flags k).2.2.2.2 j.val = true at r
    change (x.write j.val k (x.cell j.val k)).1 = _
    simp only [File.write,r,↓reduceIte]
  rw [File.pin,dite_eq_left (e.trans_lt q)] at v
  exact e.symm.trans (congrArg Fin.val v)

end Bound
end

/-! A surviving coordinate appears at exactly its former postorder offsets. -/
section
open UpperFile UpperFile.Wave
open Matrix Finset Skew Wedge Spin Spin.Deferred Front
variable {F : Type} [Field F] [DecidableEq F] {α : Addresses}
variable {x : Wave F}
variable {r : Bool} {root ρ ρ' : Fin x.width → Fin x.width}
  {c : Upper (Fin x.width)} {π p q : Fin x.width → ℤ} {s : Fin x.width → Bool}
  {Δ : Set (Fin x.width)} {Z W : List (Fin x.width)} {w b : ℤ}
  {P₀ P₁ : FamilyOut F (Fin x.width)}
  {A C H : Form F (Fin x.width → F)}
  {A₀ A₁ : Ext F (Fin x.width → F) ≃ₗ[F] Ext F (Fin x.width → F)}
  {t y : Ext F (Fin x.width → F)}
open Crop
open Refill Phys Postorder.Split Pages.Compressed Phys.Reader.Collect.Balance
variable {M : Mem (Pile F)} {D : ℕ}
open Contacts.Remap
variable {e : Fin α.1.1 ↪ Fin x.width} {φ f : Fin α.1.1 → Fin α.1.1}
  {a : Upper (Fin α.1.1)}
  {Q : FamilyOut F (Fin α.1.1)}
  {G : Ext F (Fin α.1.1 → F) ≃ₗ[F] Ext F (Fin α.1.1 → F)}
  {T : Fin α.1.1 → FamilyOut F (Fin α.1.1)}
open Spin.Fold
variable {root' : Fin x.width → Fin x.width} {k : ℕ} {v : Slip F (Fin x.width)}
namespace Bound

theorem incident (u : Repacked x α c root π q s A₁ C e φ a Q G f T)
    (h : Has (orderTag x.width x.job.1) k v) (i : Fin α.1.1) :
    Selected (x.cooledAt α) α.1.1 k i ↔ e i ∈ v.domain := by
  have sl : Slots e (x.job.next (Equiv.refl (Fin x.width)))
      (Refill.tag (x.cooledAt α) α.1.1) := u.layout.slots
  exact (sl.zone _ h.valid i).trans ((next_zone (x₀:=x.job) h.valid (e i)).trans (h.area _))

theorem duration (u : Repacked x α c root π q s A₁ C e φ a Q G f T)
    (h : Has (orderTag x.width x.job.1) k v) :
    ((x.cooledAt α).flags k).2.2.2.1 = v.width := by
  have sl : Slots e (x.job.next (Equiv.refl (Fin x.width)))
      (Refill.tag (x.cooledAt α) α.1.1) := u.layout.slots
  exact (sl.time _ h.valid).trans ((next_time (x₀:=x.job) h.valid).trans h.time)

theorem old_zone (z : Wave.Ready x r c root ρ π p s P₀ A₀ A Δ W)
    (h : Has (orderTag x.width x.job.1) k v) : v.domain ⊆ c.zone := by
  intro i g
  have b : k < x.old.1 := h.valid
  exact z.tape.taped.span.inside k (Nat.zero_le _) (by rwa [zero_add,← z.length]) i ((h.area i).mpr g)

theorem row_sign (u : Repacked x α c root π q s A₁ C e φ a Q G f T) (i : Fin α.1.1) :
    Skew.Hubs.side (small α.1.1 (x.cooledAt α).rows) i = s (e i) := by
  apply Bool.eq_iff_iff.mpr
  simpa [Skew.Hubs.side,small] using! u.layout.row i

theorem marked_point (z : Wave.Ready x r c root ρ π p s P₀ A₀ A Δ W)
    (d : Eligible x M D Z) (h : Has (orderTag x.width x.job.1) k v) :
    ∃ a, Point (x.job.archive (Equiv.refl _)) (x.job.session (Equiv.refl _))
      {i | i ∈ Z} (signs s) k v.center a := by
  obtain ⟨_,_,m,_⟩ := d.valid.licensed
  obtain ⟨j,a,h₀⟩ := m.point h.valid
  have e : j = v.center := Fin.ext (h₀.pivot.symm.trans h.pin)
  subst j
  have s₀ : Pages.sides x.board.2.1 x.job = signs s := congrArg signs (funext z.values.color)
  rw [s₀] at h₀
  exact ⟨a,h₀⟩

end Bound
end

end NR53.Branched.Rescan.Period
