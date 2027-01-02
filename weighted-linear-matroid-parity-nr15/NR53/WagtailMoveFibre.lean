import NR53.WagtailMoveContact
import NR53.FrameRunApply
import NR53.InitLabPeriodFreshPriority
import NR53.WagtailRenameBoth
import NR53.PrintArea

/-! Recover the complete routed upper forest in the compact coordinates. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.UpperFile.Wave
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

section
open Crop

section
open Refill Phys Postorder.Split Pages.Compressed Phys.Reader.Collect.Balance
variable {M : Mem (Pile F)} {D : ℕ}
open Contacts.Remap
variable {e : Fin α.1.1 ↪ Fin x.width} {φ f : Fin α.1.1 → Fin α.1.1}
  {a : Upper (Fin α.1.1)}
  {Q : FamilyOut F (Fin α.1.1)}
  {G : Ext F (Fin α.1.1 → F) ≃ₗ[F] Ext F (Fin α.1.1 → F)}
  {T : Fin α.1.1 → FamilyOut F (Fin α.1.1)}
variable (u : Repacked x α c root π q s A₁ C e φ a Q G f T)

include u

set_option maxHeartbeats 900000 in
theorem Repacked.cooled_top (g : Eligible x M D Z) :
    let B := C.pull (Spin.Crop.incl F e)
    let K := Spin.physical (forestForm B G)
    StoredAt α.1.1 (x.packAt α).rows (x.cooledAt α).blocks (x.packAt α).count Set.univ B ∧
      Upper.Routed (tag (x.cooledAt α) α.1.1) (StoredAt α.1.1 (x.packAt α).rows (x.cooledAt α).blocks)
        true 0 a φ (leafFees α.1.1 (x.packAt α).table) (q ∘ e)
          (tones α.1.1 (x.packAt α).rows) Q G ∧
      ∃ f' T', Tops (x.cooledAt α) K φ (leafFees α.1.1 (x.packAt α).table) (q ∘ e)
        (x.packAt α).count a.full G Q f' T' := by
  let B := C.pull (Spin.Crop.incl F e)
  have u₀ := u.admissible g
  have lift (o) (L) (H : Form F (Fin α.1.1 → F))
      (t : StoredAt α.1.1 (x.packAt α).rows (x.packAt α).order.result o L H) :
      StoredAt α.1.1 (x.packAt α).rows (x.cooledAt α).blocks o L H := by
    intro i r v j z
    change Runs.build (x.packAt α).order x.notes o i.val j.val = _
    rw [u₀.correct v j.isLt]
    exact t _ r v _ z
  have r := (Ordered.upperRead (Y:=(x.packAt α).table) (T:=(x.packAt α).archive)
    u.encoded u.print.stays u.print.count u.shown.cross rfl).1
  rw [← Assign.ordered_eq (x:=(x.packAt α)) u.layout] at r
  have k := r.map (u₁:=StoredAt α.1.1 (x.packAt α).rows (x.cooledAt α).blocks)
    (fun _ _ _ _ _ => lift _ _ _)
  exact ⟨lift _ _ _ u.print.contact,k,upper_complete (x:=(x.cooledAt α)) k u.key u.print.labels
    u.print.leaves (fun _ _ => rfl) (fun _ _ => rfl) u.print.count u.shown.cross⟩

end

/-! Use the same update runs to certify the logarithmic directory in the new dimension. -/
section
open Refill Contacts.Remap

def rangesAt (x : Wave F) (α : Addresses) :=
  Fast.spans (x.packAt α) x.notes x.mapAt

theorem directoryAt (h : Runs.Short.Sound (x.packAt α) x.notes x.mapAt) :
    Fast.Good (x.cooledAt α) (x.rangesAt α) ∧ Restitch.Slim.Nested (x.cooledAt α) := by
  let y : Restart.Copy F := (x.packAt α,(fun _ => 0,fun _ => 0,fun _ => 0),fun _ => 0)
  have q := Fast.source (y:=y) h
  have m := Restitch.Slim.nested_at (y:=y) h
  exact ⟨⟨q.partition,q.inside,q.live,q.hit⟩,m.has,m.up⟩

end

/-! Coordinate deletion retains the chronological order and the priority of refreshed slots. -/
section
open Refill Phys Postorder.Split Pages.Compressed Phys.Reader.Collect.Balance
variable {M : Mem (Pile F)} {D : ℕ}
open Contacts.Remap
variable {e : Fin α.1.1 ↪ Fin x.width} {φ f : Fin α.1.1 → Fin α.1.1}
  {a : Upper (Fin α.1.1)}
  {Q : FamilyOut F (Fin α.1.1)}
  {G : Ext F (Fin α.1.1 → F) ≃ₗ[F] Ext F (Fin α.1.1 → F)}
  {T : Fin α.1.1 → FamilyOut F (Fin α.1.1)}
open Restitch Rescan.Period
variable {root' : Fin x.width → Fin x.width}

theorem Repacked.priority
    (u : Repacked x α c root' (twist (Z++W) π) q (switched s (Z++W)) A₁ C e φ a Q G f T)
    (d : Ready x r c root ρ π p s P₀ A₀ A Δ W)
    (g : Upper.Installed (x.job.session (Equiv.refl (Fin x.width))) c ρ ρ' π p (signs s) A₀ A
      w b t Z W q P₁ A₁ C H)
    (ch : Chose Δ c.zone A₀ t) :
    Priority (x.cooledAt α) α.1.1 := by
  have sl : Slots e (x.job.next (Equiv.refl (Fin x.width)))
      (Refill.tag (x.cooledAt α) α.1.1) := u.layout.slots
  exact Bound.priority_of_slots d g sl u.zone (fun i => congrFun u.fees i) ch

end

end

/-! Visible pairs and hidden blocks retain their original fibres when their pivots move. -/
section
open Crop Phys

section

theorem same_fibre {root' : Fin x.width → Fin x.width}
    (l : Refill.Labels root ρ c) (n : Refill.Labels root' ρ' c)
    (g : c.Changed ρ ρ' Z) (out : ∀ i ∉ c.hidden, root' i = root i)
    {i j : Fin x.width} (e : root i = root j) : root' i = root' j := by
  by_cases h : i ∈ c.hidden
  · obtain ⟨m,t,_⟩ := (l.cut_at g h).2.2.2 j e.symm
    rw [Refill.same_hidden n h,Refill.same_hidden n m,t]
  have k : j ∉ c.hidden := fun m => h ((l.cut_at g m).2.2.2 i e).1
  rw [out i h,out j k,e]

structure Named {n m d : ℕ} {S : Selection d}
    (τ : Reprice.Task (Ordinary.Name m S) n) (c : Upper (Fin n))
    (root : Fin n → Fin n) : Prop where
  zone : c.zone = Restart.realm τ
  outside : ∀ i ∉ c.zone, root i = i
  agree : ∀ i ∈ c.zone, root i = root (Recording.label τ i)
  visible : ∀ i ∈ c.zone, i ∉ c.hidden → Recording.label τ (root i) = Recording.label τ i

variable {m d : ℕ} {S : Selection d} {τ : Reprice.Task (Ordinary.Name m S) x.width}
  {root' : Fin x.width → Fin x.width}

theorem Named.change (u : Named τ c root)
    (l : Refill.Labels root ρ c) (n : Refill.Labels root' ρ' c)
    (g : c.Changed ρ ρ' Z) (out : ∀ i ∉ c.hidden, root' i = root i) :
    Named τ c root' := by
  refine ⟨u.zone,fun i h => (out i (mt (fun z => c.hidden_subset z) h)).trans (u.outside i h),
    fun i h => same_fibre l n g out (u.agree i h),?_⟩
  intro i h z
  rw [out i z,u.visible i h z]

end

/-! Transport the naming invariant to the new compact tape, including inactive unit slots. -/
section
variable {m d : ℕ} {S V : Selection d} {τ : Reprice.Task (Ordinary.Name m S) x.width}
  {v : V ⊆ S} {z : Restart.Labels} {bits : Mem Bool}
  {τ' : Reprice.Task (Ordinary.Name m V) (z.width bits)}
  {e : Fin (z.width bits) ↪ Fin x.width} {φ f : Fin (z.width bits) → Fin (z.width bits)}
  {a : Upper (Fin (z.width bits))}
  {Q : FamilyOut F (Fin (z.width bits))}
  {G : Ext F (Fin (z.width bits) → F) ≃ₗ[F] Ext F (Fin (z.width bits) → F)}
  {T : Fin (z.width bits) → FamilyOut F (Fin (z.width bits))}

theorem Repacked.named (h : Repacked x (z.ids bits) c root π q s A₁ C e φ a Q G f T)
    (u : Named τ c root) (g : Restart.Reindexed τ v z bits e τ') :
    Named τ' a φ := by
  have zin : e ⁻¹' c.zone = a.zone := h.print.frame.full.zone
  have zt {i} : i ∈ a.zone ↔ e i ∈ c.zone := by rw [← zin];rfl
  refine ⟨zin.symm.trans (by rw [u.zone,g.axes]),?_,?_,?_⟩
  · exact fun i t => e.injective ((h.label i).trans (u.outside _ (mt zt.mpr t)))
  · intro i t
    apply e.injective
    exact (h.label i).trans ((u.agree _ (zt.mp t)).trans
      ((congrArg root (g.label i).symm).trans (h.label _).symm))
  · intro i t p
    have y : e i ∉ c.hidden := mt h.print.frame.hidden.mpr p
    apply e.injective
    exact (g.label _).trans ((congrArg (Recording.label τ) (h.label i)).trans
      ((u.visible _ (zt.mp t) y).trans (g.label i).symm))

end

end

/-! Use the actual reindexing at the physical output signs, with no assumption about the signs of removed coordinates. -/
section
open Crop
open Phys Restitch
variable {m d : ℕ} {S V : Selection d} {τ : Reprice.Task (Ordinary.Name m S) x.width}
  {sub : V ⊆ S} {z : Restart.Labels}
  {root' : Fin x.width → Fin x.width}

abbrev bitAt (x : Wave F) := x.answer.1.1.1.2.1
def updateAt (x : Wave F) (z : Restart.Labels) := z.ids x.bitAt

set_option maxHeartbeats 700000 in
theorem Ready.reissue
    (h : Ready x r c root ρ π p s P₀ A₀ A Δ W)
    (u : Named τ c root)
    (g : Upper.Installed (x.job.session (Equiv.refl (Fin x.width))) c ρ ρ' π p (signs s) A₀ A
      w b t Z W q P₁ A₁ C H)
    (l : Next x c root' ρ' (twist (Z++W) π) q (switched s (Z++W)) P₁ A₁ C H)
    (out : ∀ i ∉ c.hidden, root' i = root i)
    (ch : Chose Δ c.zone A₀ t)
    {e : Fin (z.width x.bitAt) ↪ Fin x.width}
    {τ' : Reprice.Task (Ordinary.Name m V) (z.width x.bitAt)}
    (v : Restart.Reindexed τ sub z x.bitAt e τ') :
    ∃ φ a Q G f T,
      Repacked x (x.updateAt z) c root' (twist (Z++W) π) q (switched s (Z++W)) A₁ C
        e φ a Q G f T ∧
      Named τ' a φ ∧ Priority (x.cooledAt (x.updateAt z)) (z.width x.bitAt) := by
  have nm := u.change h.labels l.labels g.reversal.changes out
  have cs : (fun i : Fin x.width => x.bitAt i.val) = switched s (Z++W) := funext l.clear.color
  have addr := v.address
  rw [cs] at addr
  have room : c.zone ⊆ Set.range e := by rw [u.zone]; exact v.range
  obtain ⟨φ,a,Q,G,f,T,b⟩ := l.repacked nm.outside addr room h.virtual
  exact ⟨φ,a,Q,G,f,T,b,b.named nm v,b.priority h g ch⟩

end

end NR53.Branched.UpperFile.Wave
