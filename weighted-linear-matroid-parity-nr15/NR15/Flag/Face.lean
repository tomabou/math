import NR15.Flag.Probe
import NR53.WideLabUpperWaveSizes

/-! Exposed reversals. The charge uses the number of selected
coordinates, as distinct from the height of the available board. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Face
open NR53 NR53.Branched NR53.Branched.UpperFile NR53.Front
open Wedge Spin Spin.Deferred Ledger.Pack
open NR53.Phys.Reader.Collect.Balance
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {x : Wave F} {M : Mem (Pile F)} {h s n D : ℕ} {δ : ℝ}

def flips (x : Wave F) := (Flip.build x.flipArg).2.1.1
def cost (δ : ℝ) (h s n D : ℕ) :=
  Panel.fee δ h s n * ((logFactor n:ℝ)+logFactor D+1)

structure Space (x : Wave F) (M : Mem (Pile F)) (h s n D : ℕ) : Prop where
  capacity : Wave.Capacity x
  columns : Checked x.width x.job.1
  uses : Uses x.width x.job.1 M
  lengths : ∀ i < x.width, (M i).2.1 ≤ D
  pos : 0 < x.width
  size : x.width+2*x.old.1+1 ≤ n
  high : x.height ≤ h*h
  quota : h+flips x ≤ s
  slots : Panel.Limits h (flips x+2*x.old.1+1) s

theorem live_le (x : Wave F) : x.job.shape.live.card ≤ flips x := by
  have a : Lists x.flips x.width (Flip.build x.flipArg).2.1 := enumerate_spec _ _
  unfold flips
  rw [← Wave.enumerated a]
  refine Finset.card_le_card ?_
  intro i u
  obtain ⟨d,z⟩ := Finset.mem_filter.mp u
  refine Finset.mem_filter.mpr ⟨d,?_⟩
  have e : i < x.width := Finset.mem_range.mp d
  rw [Wave.flips,tab_in _ _ e,ite_eq_left (show x.live i = true from z)]

section
variable {r : Bool} {root ρ : Fin x.width → Fin x.width}
  {c : Upper (Fin x.width)} {π p : Fin x.width → ℤ} {b : Fin x.width → Bool}
  {Δ : Set (Fin x.width)} {W : List (Fin x.width)}
  {P₀ : FamilyOut F (Fin x.width)} {A : Form F (Fin x.width → F)}
  {A₀ : Ext F (Fin x.width → F) ≃ₗ[F] Ext F (Fin x.width → F)}

theorem checked (d : Wave.Ready x r c root ρ π p b P₀ A₀ A Δ W) : Checked x.width x.job.1 := by
  intro k l
  change k < x.old.1 at l
  exact checked_upper d.tape (Nat.zero_le _) (by rw [zero_add,← d.length]; exact l)
end

variable (d : 0 < δ) (z : Space x M h s n D)
include z

theorem Space.width : x.width ≤ n := by have := z.size;omega
theorem Space.nodes : x.old.1+1 ≤ h*h := by have := z.slots.inner;omega

theorem Space.window : Panel.Limits h x.job.shape.mass s := by
  have g := z.slots
  have b : x.job.shape.mass ≤ flips x+2*x.old.1+1 :=
    Nat.add_le_add_right (Nat.add_le_add_right (live_le x) _) _
  exact ⟨g.big,b.trans g.inner,g.outer,(Nat.mul_le_mul_left h b).trans g.span⟩

theorem Space.pile (i : ℕ) (v : i < x.width) : (logFactor (M i).2.1:ℝ) ≤ logFactor D :=
  Nat.cast_le.mpr (logFactor_mono (z.lengths _ v))

include d
theorem Space.area : ((h*h:ℕ):ℝ)*n ≤ Panel.fee δ h s n := z.slots.area d.le n
theorem Space.basic : Panel.fee δ h s n ≤ cost δ h s n D :=
  le_mul_of_one_le_right (by unfold Panel.fee;positivity) (by simp;positivity)
theorem Space.meter : ((h*h:ℕ):ℝ)*n ≤ cost δ h s n D :=
  (z.area d).trans (z.basic d)

theorem Space.axes : (x.width:ℝ) ≤ cost δ h s n D :=
  (Nat.cast_le.mpr z.width).trans
    ((le_mul_of_one_le_left (Nat.cast_nonneg _) (Nat.one_le_cast.mpr
      (Nat.mul_pos z.slots.pos z.slots.pos))).trans (z.meter d))

theorem Space.budget : 1 ≤ cost δ h s n D :=
  (Nat.one_le_cast.mpr z.pos).trans (z.axes d)

theorem Space.chart : (x.height:ℝ)*x.width ≤ cost δ h s n D :=
  (mul_le_mul (Nat.cast_le.mpr z.high) (Nat.cast_le.mpr z.width)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans (z.meter d)

theorem Space.unpack :
    Unpack.span (Unpack.layout x.job.1) * logFactor D ≤ cost δ h s n D := by
  have e : Unpack.span (Unpack.layout x.job.1) ≤ Panel.fee δ h s n := by
    apply le_trans _ (z.area d)
    change ((x.old.1:ℝ)+1)*((x.width:ℝ)+1) ≤ _
    have v := z.size
    exact_mod_cast Nat.mul_le_mul z.nodes (show x.width+1 ≤ n by omega)
  exact mul_le_mul e (by norm_cast;omega) (by positivity) (by unfold Panel.fee;positivity)

theorem Space.refresh : Post.bill δ (Unpack.rebuild x.job M) h s ≤ cost δ h s n D := by
  unfold Post.bill cost
  have e : x.job.shape.breadth ≤ n := z.size
  change Panel.fee δ h s x.job.shape.breadth * ((logFactor x.width:ℝ)+1) ≤ _
  have l := logFactor_mono z.width
  unfold Panel.fee
  gcongr
  all_goals first | exact e | norm_cast;omega

end NR15.Flag.Face

