import NR15.Tier.XpPage
import NR15.Tier.XpFee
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




open Phys.Reader.Collect.ByOwner

theorem fee_leg (h : Segment rr color o l s)
    (v : Laid τ rr o l s a color κ π p G z)
    (w : Point τ rr a color init o κ π p G)
    (e : Scale n a m (zeroInput τ a κ π)) (i : Fin n) :
    rr.tall (o+l) i - rr.tall o i < spanAt (record (Uncut.thin (conclude z))) i.val →
    π i = leafPrice n (Uncut.thin (conclude z)) i := by
  obtain ⟨x,y⟩ := done h v e
  have r := laid_leaf h v w
  unfold Laid at v
  obtain ⟨_,_,_,_,_,_,_,_,u,_⟩ := v.ready
  have b := ((rise_finish x y v.ground v.depth).2 i).cost
  rw [packet_length] at b
  intro g
  rw [h.removed,add_sub_cancel_left] at g
  change π i = leafPrice n (conclude z) i
  rw [← r]
  exact (fee_sailed u h.formation.joined (Front.walk u.ready) i v.init.depth (by
    rw [v.limit];omega)).symm

local notation "p₀" => zeroInput τ (Refill.File.rows file)

theorem Trail.stable (t : Trail τ file vs π init form₀ k κ q' p G)
    (f : DataAt τ file vs disp init form₀) (e : k ≤ vs.1.1) (b : m ≤ k) :
    ∃ κ₀ q₀ P' D',
      Trail τ file vs π init form₀ m κ₀ q₀ P' D' ∧
      ∀ i, let diff := (r₀).tall o₀ i - (r₀).tall (cut vs.1 m) i
        Paths n (p₀ κ₀ q₀) (p₀ κ q') i diff ∧
        (diff < spanAt κ i.val → q₀ i = q' i) := by
  induction t with
  | start t =>
    obtain rfl := Nat.eq_zero_of_le_zero b
    exact ⟨_,_,_,_,.start t,fun i => ⟨by rw [sub_self];exact Paths.refl _ _ _,fun _ => rfl⟩⟩
  | @move k₁ κ₁ q₁ p₁ G₁ D₁ z₁ t v r w ih =>
    rcases lt_or_eq_of_le b with h|rfl
    · have u := Nat.le_of_succ_le e
      obtain ⟨κ₂,q₂,P₂,D₂,z,a⟩ := ih u (Nat.le_of_lt_succ h)
      refine ⟨_,_,_,_,z,?_⟩
      intro i
      have y := (paths_leg (f.flow.interval e) v (t.scale f u)).2 i
      have c := fee_leg (f.flow.interval e) v t.edge.point (t.scale f u) i
      have d := ((rise_leg (f.flow.interval e) v (t.scale f u)).2 i).cost
      rw [f.flow.length e] at y c d
      rw [packet_length,packet_length] at d
      have b₁ := (a i).1.trans y
      have g := (a i).1.pos
      dsimp only
      constructor
      · convert b₁ using 1
        omega
      intro h₁
      exact ((a i).2 (by omega)).trans (c (by omega))
    exact ⟨_,_,_,_,.move t v r w,fun _ => ⟨by rw [sub_self];exact Paths.refl _ _ _,fun _ => rfl⟩⟩

end NR15.Small.Screen.Dual.Forecast.Sprint
