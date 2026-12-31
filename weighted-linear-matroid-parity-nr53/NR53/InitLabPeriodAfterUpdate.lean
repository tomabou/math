import NR53.WagtailRearmFile
import NR53.InitLabPeriodGateOld
import NR53.InitLabPeriodTransferSlots
import NR53.WagtailMoveFace

/-! Selected positions include only the exchanged singleton axes. In particular they never contain a dummy gate. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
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
open Phys Refill Recovery.Extract Restart
open scoped Classical
variable {m d : ℕ} {S V : Selection d} {τ : Reprice.Task (Ordinary.Name m S) x.width}
  {sub : V ⊆ S} {z : Restart.Labels}
  {root' : Fin x.width → Fin x.width}
  {M : Mem (Pile F)} {D : ℕ} {len : Mem ℕ}
variable {e : Fin (z.width x.bitAt) ↪ Fin x.width}
    {τ' : Reprice.Task (Ordinary.Name m V) (z.width x.bitAt)}
    {φ f : Fin (z.width x.bitAt) → Fin (z.width x.bitAt)}
    {a : Upper (Fin (z.width x.bitAt))}
    {Q : FamilyOut F (Fin (z.width x.bitAt))}
    {G : Ext F (Fin (z.width x.bitAt) → F) ≃ₗ[F] Ext F (Fin (z.width x.bitAt) → F)}
    {T : Fin (z.width x.bitAt) → FamilyOut F (Fin (z.width x.bitAt))}

namespace Bound

theorem no_gate_pick (hw : W = singles (removed (Units τ) V)) (j : ↥S) :
    gate τ j ∉ W := by
  rw [hw]
  intro h
  obtain ⟨i,_,d⟩ := removed_iff.mp (singles_mem.mp h)
  exact unit_active τ i ⟨j,d⟩

theorem pulled_unit (v : Reindexed τ sub z x.bitAt e τ') (j : ↥V) :
    e (Units τ' j) = Units τ ⟨j.val,sub j.property⟩ :=
  v.same (.inr j,false)

theorem no_gate_flip (nm : Named τ c root) (hw : W = singles (removed (Units τ) V))
    (zs : ∀ i ∈ Z, i ∈ c.zone) (j : ↥S) :
    gate τ j ∉ Z ++ W := by
  intro h
  have i := (List.mem_append.mp h).resolve_right (no_gate_pick hw j)
  exact gate_out τ j (nm.zone ▸ zs _ i)

/-! The pivot identity and the recorded reindexing transport all outside-gate data to the restricted matrix. -/
set_option maxHeartbeats 680000 in
theorem GateFacts.reversed (o : GateFacts τ π p s A)
    (nm : Named τ c root) (hw : W = singles (removed (Units τ) V))
    (h : Wave.Ready x r c root ρ π p s P₀ A₀ A Δ W)
    (g : Upper.Installed (x.job.session (Equiv.refl (Fin x.width))) c ρ ρ' π p (signs s) A₀ A
      w b t Z W q P₁ A₁ C H)
    (v : Reindexed τ sub z x.bitAt e τ') :
    GateFacts τ' (twist (Z++W) π ∘ e) (q ∘ e) (switched s (Z++W) ∘ e)
      (C.pull (Crop.incl F e)) := by
  have keep (i : Fin (z.width x.bitAt)) (k : i ∉ realm τ') : e i ∉ realm τ := by
    intro b
    exact k (v.axes ▸ (show i ∈ e ⁻¹' realm τ from b))
  have outside (i : Fin x.width) (k : i ∉ realm τ) : q i = twist W p i :=
    g.outside _ (by rwa [nm.zone])
  have clean (j : ↥S) : ∀ i, Spin.physical C (gate τ j) i = 0 :=
    quiet_reversal h.tape.taped.built g.reversal (by rw [nm.zone];exact gate_out _ _)
      (no_gate_pick hw j) (o.silent _ ⟨j,rfl⟩)
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rintro _ ⟨j,rfl⟩ i
    change C.val (Crop.incl F e (axis F (gate τ' j))) (Crop.incl F e (axis F i)) = 0
    rw [incl_axis,incl_axis,v.gates]
    exact clean _ _
  · intro i k
    have b := keep _ k
    have z₀ : e i ∉ Z := fun m => b (nm.zone ▸ g.reversal.subset _ m)
    rw [Function.comp_apply,Function.comp_apply,outside _ b]
    simp only [twist,List.mem_append,z₀,false_or,o.outer _ b]
  · rintro _ ⟨j,rfl⟩
    rw [Function.comp_apply,v.gates,outside _ (gate_out _ _),twist,
      o.quiet _ ⟨_,rfl⟩,neg_zero,ite_self]
  · intro j
    rw [Function.comp_apply,pulled_unit v,outside _ (unit_out _ _),twist]
    have a := o.even ⟨j.val,sub j.property⟩
    split <;> omega
  · intro j
    rw [Function.comp_apply,pulled_unit v,hw]
    exact unflipped nm sub g.reversal.subset o.light j
  obtain ⟨b,r⟩ := o.uniform
  refine ⟨b,fun j => ?_⟩
  rw [Function.comp_apply,v.gates,switched,ite_eq_right (no_gate_flip nm hw g.reversal.subset _)]
  exact r _

/-! The compressed replacement file contains the legal root form and required singleton observations on its real rows. -/
theorem surface_repacked
    (u : Repacked x (x.updateAt z) c root' π q s A₁ C e φ a Q G f T)
    (el : Eligible x M D Z)
    (o : GateFacts τ' (π ∘ e) (q ∘ e) (s ∘ e) (C.pull (Crop.incl F e))) :
    let y := x.cooledAt (x.updateAt z)
    SurfaceData τ' y a (q ∘ e) (C.pull (Crop.incl F e)) ∧ UniformGate τ' y.rows := by
  intro y
  have r : rowBits (z.width x.bitAt) y.rows = s ∘ e := by
    rw [← Restart.side_eq]
    exact funext (row_sign u)
  refine ⟨⟨(u.cooled_top el).1,?_,u.shown.legal,u.shown.cross,o.silent,o.quiet,o.even,?_⟩,?_⟩
  · intro i h
    exact (o.outer i h).trans (congrFun u.fees i).symm
  · intro j
    exact (u.layout.row _).mpr (o.light _)
  unfold UniformGate
  rw [r]
  exact o.uniform

end Bound

/-! The implementation takes precisely the second projection of the forwarded result, retaining no old plate coefficients. -/
section
open Substitute.Pool Ordinary
variable {a₁ : Ordinary.Answer} {opt : ℕ × ℕ × Bool}
   {sub₁ : chosen d a₁.2 ⊆ S}
   {τ₂ : Reprice.Task (Ordinary.Name m (chosen d a₁.2)) (z.width x.bitAt)}
namespace Bound

def afterUpdate (x : Wave F) (z : Restart.Labels) (len : Mem ℕ)
    (m width span tick : ℕ) : Reentry F :=
  let α := x.updateAt z
  incoming (x.cooledAt α) (x.rangesAt α) (z.output x.bitAt)
    (z.signal F x.bitAt) m width span tick (x.virtualAt α) (pullLengths α len)

end Bound
end

end NR53.Branched.Rescan.Period
