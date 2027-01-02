import NR15.Tier.XaJoin
import NR15.Tier.XbWalk
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Small.Screen.Dual.Forecast.Sprint
open NR15.Radius NR15.Chamber
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Observed
open Matrix Finset Skew Skew.Hubs Front Wedge Phys Classical
variable {F U H : Type} [Field F] {n : ℕ} [Fintype U]
  {B : Family F (Fin n) U} {A : Hubs B H} {P₀ : H → FamilyOut F (Fin n)}
  {d P Q : Fin n → ℤ} {t u α : ℤ} {K C D G J R : Matrix (Fin n) (Fin n) F}
  {x : Fin n → F} [DecidableEq F] {z z' : Cabinet F}
  {M N W : (Fin n → F) →ₗ[F] (Fin n → F)} {root : Fin n → Fin n}
variable {V : Type} [Fintype V] {s : Fin n} {color : Fin n → Bool}
  {times : V → ℤ} {f : V → Fin n → F}
open Wedge.Spin Phys.Reader
variable {π p σ : Fin n → ℤ} {κ : Replace.Packet F} {β : Spin.Structure (Fin n)}
  {r : Bool} {T : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {H₀ : Form F (Fin n → F)}
open Phys.Reader.Collect Roll
open Branched
variable {X : Type} [Fintype X] {τ : Reprice.Task X n} {a : ℕ}
  {labels : Mem ℕ} {fees : Mem ℤ} {c : Mem F} {l : ℕ} {grid : Grid F}
  {ans : Cabinet F × Grid F} {base : Mem ℕ} {y : Roll.Layer F}
  {κ' : Replace.Packet F} {M₀ : Mem (Pile F)} {β' : Spin.Structure (Fin n)}
open Postorder.Split.Pages Postorder.Split.Pages.Compressed Collect.Splitter
variable {Y : Type} {q : Fin n → Y} {ι : Type*} {δ : ℝ} {time : ι → ℝ}
  {n₀ a₀ b₀ : ι → ℕ} {Z : ι → Cabinet F} {Z₀ : ι → Reduce.Peel.State F}
  {zp : Reduce.Peel.State F} {Y₀ : ι → Roll.Layer F}
open Wedge.Spin.Fold
variable {xs : List (Slip F (Fin n))} {b : Slip F (Fin n)}
  {y₀ : Refill.File F} {z₀ : Cabinet F}


open Postorder.Split Contacts.Remap Branched.Refill Old Sparse
variable {file : Refill.File F} {vs : Fast.Ranges}
  {init : Fin n → ℤ} {form₀ : Form F (Fin n → F)}
  {o k m : ℕ} {rr : Route F n Y} {disp : Display F} {trial : Mem F}

variable [NeZero n]
local notation "r₀" => Old.replay τ file form₀
local notation "o₀" => Postorder.Split.cut (Prod.fst vs) k
local notation "l₀" => blockSize (Prod.fst vs) k
local notation "s₀" => pivotAt n file vs k
local notation "w₀" => paper file vs disp
local notation "count₀" => Prod.fst (Prod.fst vs) + Prod.fst (Prod.fst vs)

set_option maxHeartbeats 1100000
local notation "c₀" => rowBits n (Refill.File.rows file)
local notation "δ₀" => slack (Refill.File.rows file) π init
local notation "h₀" => handle file vs k
local notation "d₀" => Route.delay r₀ o₀ l₀
local notation "L₀" => Route.now r₀ o₀ l₀



open NR15.Watch
open NR53.Phys.Uncut NR15.Small.Screen.Archive
variable {q' : Fin n → ℤ} {i j : Fin n}



theorem paths_finish (h : Scale n a m z) (q : Observed.Source n a z)
    (g : Ground n (stamp τ) z) (t : ∀ i, TrueDepth (piles n z i)) :
    let κ := record (Uncut.thin z)
    let π := leafPrice n (Uncut.thin z)
    Scale n a m (zeroInput τ a κ π) ∧
    ∀ i, Paths n z (zeroInput τ a κ π) i 0 := by
  let κ := record (Uncut.thin z)
  let π := leafPrice n (Uncut.thin z)
  obtain ⟨l,u⟩ := read_piles q.rapid g t (padAxes π 0) a
  have r : Bridge n z (zeroInput τ a κ π) :=
    bridged h.height (skim_input _ _ _ _ _ (fun _ _ _ => 0) _ _ _) l u
  obtain ⟨cc₀,dd₀⟩ := traced_finish (τ:=τ) h q g t
  refine ⟨cc₀,fun i => paths_recode dd₀ (fun j => (r.links j).height) r.top ?_⟩
  intro j
  change Watch.Save (z.2 j.val) ((emptyPage n a (stamp τ) (padAxes π 0) κ).towers j.val) _
  rw [u,Small.Screen.cap,tab_in _ _ j.isLt]
  refine ⟨le_rfl,?_⟩
  intro l w
  change l < (z.2 j.val).2.1 at w
  simp only [core,canon,tab_in _ _ w,Archive.fill]

set_option maxHeartbeats 1000000 in
theorem paths_leg (h : Segment rr color o l s)
    (v : Laid τ rr o l s a color κ π p G z)
    (e : Scale n a m (zeroInput τ a κ π)) :
    let κ' := record (Uncut.thin (conclude z))
    let π' := leafPrice n (Uncut.thin (conclude z))
    Scale n a (m+1) (zeroInput τ a κ' π') ∧
    ∀ i, Paths n (zeroInput τ a κ π) (zeroInput τ a κ' π') i
      (rr.tall (o+l) i - rr.tall o i) := by
  obtain ⟨x,y⟩ := done h v e
  unfold Laid at v
  obtain ⟨a₁,b₁⟩ := paths_finish x y v.ground v.depth
  refine ⟨a₁,?_⟩
  intro i
  obtain ⟨_,_,_,_,_,_,_,_,w,_⟩ := v.ready
  have start₁ : Paths n (zeroInput τ a κ π) z i 0 := by
    have rb : Paths n (zeroInput τ a κ π) (Uncut.thin z) i 0 := by
      rw [v.run.input]
      exact paths_recode (fun _ => Retained.refl _ _) (fun _ => rfl)
        (fun _ => rfl) (fun _ => ⟨le_rfl,fun _ _ => rfl⟩)
    exact rb.trans (paths_thin z i)
  have step := paths_sailed w h.formation.joined (Front.walk w.ready) i v.init.depth
  have end₁ := (start₁.trans step).trans (b₁ i)
  rw [zero_add,add_zero,v.limit] at end₁
  rw [h.removed,add_sub_cancel_left]
  exact end₁

end NR15.Small.Screen.Dual.Forecast.Sprint


