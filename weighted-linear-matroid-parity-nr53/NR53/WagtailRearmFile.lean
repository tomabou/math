import NR53.WagtailMoveLengths
import NR53.OrielAxes
import NR53.ExtractCarried
import NR53.WagtailChargeBounds

/-! A retained singleton does not occur in the pivot support, so it stays a row. -/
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
open Crop
open Phys Refill Rescan.Period Recovery.Extract
variable {m d : ℕ} {S V : Selection d} {τ : Reprice.Task (Ordinary.Name m S) x.width}
  {sub : V ⊆ S} {z : Restart.Labels}
  {root' : Fin x.width → Fin x.width}
  {M : Mem (Pile F)} {D : ℕ} {len : Mem ℕ}

theorem unflipped (nm : Named τ c root) (sub : V ⊆ S) (zs : ∀ i ∈ Z, i ∈ c.zone)
    (lit : ∀ i, s (Restart.Units τ i) = true) (j : ↥V) :
    switched s (Z++singles (removed (Restart.Units τ) V))
      (Restart.Units τ ⟨j.val,sub j.property⟩) = true := by
  let k : ↥S := ⟨j.val,sub j.property⟩
  have hz : Restart.Units τ k ∉ Z := by
    intro h
    have y := zs _ h
    rw [nm.zone] at y
    exact Restart.unit_out τ k y
  have hw : Restart.Units τ k ∉ singles (removed (Restart.Units τ) V) := by
    intro h
    obtain ⟨i,o,e⟩ := removed_iff.mp (singles_mem.mp h)
    rw [Restart.unit_inj τ e] at o
    exact o j.property
  have t : Restart.Units τ k ∉ Z++singles (removed (Restart.Units τ) V) :=
    fun h => (List.mem_append.mp h).elim hz hw
  unfold switched
  rw [ite_eq_right t]
  exact lit _

/-! The whole restart invariant on the exact compact file passed to the next call. -/
def Reissued (x : Wave F) (z : Restart.Labels) (len : Mem ℕ)
    (τ' : Reprice.Task (Ordinary.Name m V) (z.width x.bitAt))
    (φ : Fin (z.width x.bitAt) → Fin (z.width x.bitAt))
    (a : Upper (Fin (z.width x.bitAt))) :=
  let α := x.updateAt z
  Bound.InPort (x.cooledAt α) τ' (z.output x.bitAt) φ (x.virtualAt α) (x.rangesAt α) a ∧
    Lengths a φ (pullLengths α len) ∧ FitsAt x α

set_option maxHeartbeats 800000 in
theorem Ready.reopen
    (h : Ready x r c root ρ π p s P₀ A₀ A Δ W)
    (nm : Named τ c root) (large : LargeBlocks c root) (times : Lengths c root len)
    (lit : ∀ i, s (Restart.Units τ i) = true)
    (hw : W = Rescan.Period.singles (removed (Restart.Units τ) V))
    (g : Upper.Installed (x.job.session (Equiv.refl (Fin x.width))) c ρ ρ' π p (signs s) A₀ A
      w b t Z W q P₁ A₁ C H)
    (l : Next x c root' ρ' (twist (Z++W) π) q (switched s (Z++W)) P₁ A₁ C H)
    (out : ∀ i ∉ c.hidden, root' i = root i)
    (ch : Chose Δ c.zone A₀ t)
    {e : Fin (z.width x.bitAt) ↪ Fin x.width}
    {τ' : Reprice.Task (Ordinary.Name m V) (z.width x.bitAt)}
    (v : Restart.Reindexed τ sub z x.bitAt e τ')
    (sz : z.size = x.width) (el : Eligible x M D Z) :
    ∃ φ a Q G f T,
      Repacked x (x.updateAt z) c root' (twist (Z++W) π) q (switched s (Z++W)) A₁ C
        e φ a Q G f T ∧ Reissued x z len τ' φ a := by
  obtain ⟨φ,a,Q,G,f,T,y,n,u⟩ := h.reissue nm g l out ch v
  have wide := y.large large h.labels l.labels g.reversal.changes out
  have base (j : ↥V) : x.bitAt (Restart.Units τ ⟨j.val,sub j.property⟩).val = true := by
    refine (l.clear.color _).trans ?_
    rw [hw]
    exact unflipped nm sub (fun i t => ((g.reversal.mask ch i).mp t).1) lit j
  exact ⟨φ,a,Q,G,f,T,y,y.port v n wide u base el,
    y.lengths times h.labels l.labels g.reversal.changes,fits_at sz el.sized (y.sound el)⟩

end NR53.Branched.UpperFile.Wave
