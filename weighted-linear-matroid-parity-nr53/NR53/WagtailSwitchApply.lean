import NR53.WagtailChargeOrdinary
import NR53.RobinMaskArrays
import NR53.RobinMaskTest
import NR53.WagtailChargeExceptional

/-! Real trigger for the shallow execution, derived from the two support scans. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period.Stock.Cargo
open Finset Front Phys UpperFile
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {a : I → Stock.Cargo F} {x : Stock.Cargo F} {z : I → Restart.Labels}
  {len : I → Mem ℕ} {N H d m : I → ℕ} {U r h k : ℕ} {δ : ℝ}

theorem Sound.short_rate
    (u : Sound x r h k U)
    (short : x.short = true) (num : r ≤ x.1.2.2^12) (cap : x.1.2.2^12 ≤ U)
    (deep : 4*(h+2)+5+k ≤ 10000*x.1.2.2^4) :
    ∃ Z, Wave.Measured x.launch x.cells r U x.1.2.2 (9*x.1.2.2^8)
      x.depth (4*(h+2)+5+k) Z := by
  obtain ⟨Z,w,v,l⟩ := u.pivots
  have y := short
  simp only [Cargo.short,Bool.and_eq_true,decide_eq_true_eq] at y
  exact ⟨Z,u.smooth,w,u.log,u.shallow,by omega,by omega,num,cap,le_rfl,deep⟩

def sourceAt (x : Stock.Cargo F) (s : Restart.Labels) (l : Mem ℕ) :=
  (x.fromCabinet,s,l)
def nextAt (x : Stock.Cargo F) (s : Restart.Labels) (l : Mem ℕ) :=
  x.launch.forward s l

theorem switch_narrow (e : 0 < δ) (t : δ ≤ 1/2)
    (y : ∀ i, Sound (a i) (m i) (H i) (d i) (N i))
    (short : ∀ i, (a i).short = true)
    (num : ∀ i, m i ≤ (a i).1.2.2^12) (cap : ∀ i, (a i).1.2.2^12 ≤ N i)
    (deep : ∀ i, 4*(H i+2)+5+d i ≤ 10000*(a i).1.2.2^4)
    (f : ∀ i, Wave.FitsAt (a i).launch ((a i).launch.updateAt (z i)))
    (lin : ∀ i, Restart.linear (z i) ≤ 4*(N i:ℝ)) (len : I → Mem ℕ) :
    Paid F (fun i => (a i).launch.loaded (a i).cells (z i) (len i))
      (fun i => nextAt (a i) (z i) (len i))
      (fun i => Wave.ordinaryFee δ (a i).1.2.2 (N i)) := by
  choose Y g using fun i => (y i).short_rate (short i) (num i) (cap i) (deep i)
  exact Wave.ordinary_forward e t (fun i => (a i).launch) (fun i => (a i).cells)
    (fun i => (a i).depth) Y m N (fun i => (a i).1.2.2) (fun i => 9*(a i).1.2.2^8)
    (fun i => 4*(H i+2)+5+d i) g z len f lin

/-! Choose the charged implementation from two counts of the actual finite report. -/
set_option maxHeartbeats 700000 in
theorem forward_switch (e : 0 < δ) (t : δ ≤ 1/2) (b : Budget T)
    (p : ∀ i, (((a i).1.1.2+(a i).1.1.1:ℕ):ℝ) ≤ T i)
    (r : ∀ i, ((a i).1.2.1:ℝ) ≤ T i)
    (y : ∀ i, Sound (a i) (m i) (H i) (d i) (N i))
    (g : ∀ i, readBudget (N i) (m i) (H i+2) (d i) ≤ T i)
    (num : ∀ i, m i ≤ (a i).1.2.2^12) (cap : ∀ i, (a i).1.2.2^12 ≤ N i)
    (deep : ∀ i, 4*(H i+2)+5+d i ≤ 10000*(a i).1.2.2^4)
    (f : ∀ i, Wave.FitsAt (a i).launch ((a i).launch.updateAt (z i)))
    (lin : ∀ i, Restart.linear (z i) ≤ 4*(N i:ℝ))
    (rapid : ∀ i, (a i).short = true → Wave.ordinaryFee δ (a i).1.2.2 (N i) ≤ T i)
    (slow : ∀ i, (a i).short = false → Wave.allowance δ (m i) (N i) ≤ T i)
    (len : I → Mem ℕ) :
    Paid F (fun i => sourceAt (a i) (z i) (len i))
      (fun i => nextAt (a i) (z i) (len i)) T := by
  have x := Paid.input (F:=F) (T:=T) (a:=fun i => sourceAt (a i) (z i) (len i))
  have test := x.fst.seq (paid_short b p r)
  have setup := (x.fst.seq (paid_launch b p r y g)).pair x.snd
  let out := fun i => nextAt (a i) (z i) (len i)
  apply (Paid.choose (b:=out) (d:=out) b test ?_ ?_).congr (fun i => ite_self ..)
  · let j : {i // (a i).short = true} → I := Subtype.val
    refine (setup.pull j).seq ?_
    exact (switch_narrow (a:=a ∘ j) (m:=m ∘ j) (N:=N ∘ j) (H:=H ∘ j)
      (d:=d ∘ j) (z:=z ∘ j) e t (fun i => y i) (fun i => i.property)
      (fun i => num i) (fun i => cap i) (fun i => deep i)
      (fun i => f i) (fun i => lin i) (len ∘ j)).mono (fun i => rapid i i.property)
  · let j : {i // (a i).short = false} → I := Subtype.val
    refine (setup.pull j).seq ?_
    exact (Wave.broad_forward e (fun i => (a (j i)).launch) (fun i => (a (j i)).cells)
      (m ∘ j) (N ∘ j) (fun i => (y i).smooth) (z ∘ j) (len ∘ j)
      (fun i => f i) (fun i => lin i)).mono (fun i => slow i i.property)

end NR53.Branched.Rescan.Period.Stock.Cargo
