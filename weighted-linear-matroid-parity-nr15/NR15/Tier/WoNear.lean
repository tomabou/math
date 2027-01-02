import NR15.Tier.WbEnd
import NR15.Tier.WmShared
import NR15.Tier.WjPeer
import NR15.Tier.WnLive
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Small.Screen.Dual.Terminal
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


open Postorder.Split Contacts.Remap Branched.Refill Old Gauge Sparse
variable [NeZero n] {file : Refill.File F}
  {init π' p' : Fin n → ℤ} {cuts : Postorder.Split.Table} {form₀ : Form F (Fin n → F)}
  {o : ℕ} {rr : Route F n Y}

open NR15.Radius NR53.Branched.Reduce.Peel NR53.Phys.Reader.Collect.ByOwner
variable {δ₀ : ℤ} {i j : Fin n} {vs vs' : Fast.Ranges}
local notation "r₀" => Old.replay τ file form₀
local notation "file₁" => emptyPage n (Refill.File.rows file) (Refill.File.root file) (padAxes π' 0) κ'
local notation "r₁" => Old.replay τ file₁ H₀
local notation "c₀" => rowBits n (Refill.File.rows file)
local notation "c₁" => Recording.label τ
set_option maxHeartbeats 1200000

theorem paint_pair (a : Old.Source τ file r β π p init J C W)
    (v : PairMap τ G) : Preserves G c₀ c₀ := by
  intro i j h
  have d := a.same i j (v.local_pair i j h)
  cases e : c₀ i <;> cases g : c₀ j <;> simp [tones,Branched.signs,e,g] at d ⊢

theorem Stitched.outcome (a : Old.Source τ file r β π p init J C W)
    (x : Stitched δ₀ τ file β p init J C W κ' π' p' G) :
    ∃ (γ : Spin.Structure (Fin n)) (D : Matrix (Fin n) (Fin n) F)
      (M : (Fin n → F) →ₗ[F] (Fin n → F)),
      Old.Source τ file₁ true γ π' p' π' (transport G J) (transport D C) M ∧
      NR15.Radius.Window p p' D δ₀ ∧ Pulls D M (relabel W G) := by
  obtain ⟨γ,D,M,_,_,w,_,_,_,h,_,v⟩ := x.pending
  exact ⟨γ,D,M,⟨v,a.rows,fun i => (pad_axis π' 0 i).symm,x.toll,a.same,
    Sparse.paint (paint_pair (file:=file) a x.pair) a.side,fun i => le_rfl⟩,w,h⟩

theorem Stitched.nearly (a : Old.Source τ file r β π p init J C W)
    (c : Old.Scene τ file r β p init J C W vs.1 form₀)
    (v : Wide n file.tape) (d : 0 ≤ δ₀)
    (x : Stitched δ₀ τ file β p init J C W κ' π' p' G)
    (g : RunsTo r₁ c₀ κ'.1) (i : Fin n) :
    Nearby r₀ r₁ file.count κ'.1 δ₀ i := by
  obtain ⟨γ,D,M,e,f,b⟩ := x.outcome a
  have w (j : Fin n) (z : c₁ i ≠ c₁ j) :
      |shared file.tape i j 0 file.count - shared κ' i j 0 κ'.1| ≤ δ₀ :=
    gauge_shared a.book e.book x.pair f b d z
  have h := x.lengths i
  have u : (r₁).tall κ'.1 i = spanAt κ' i.val := final_length _ file₁ H₀ i
  have t : (r₀).tall file.count i = spanAt file.tape i.val := final_length _ _ _ _
  refine nearby (root:=c₁) c.flow.rows g (fun _ _ y => y) (fun _ _ y => y) d ?_ ?_ ?_
  · have := abs_nonneg (π' i - init i)
    omega
  · rcases peer c v le_rfl i with y|⟨j,y,s⟩
    · omega
    have m := abs_le.mp (w j y)
    have m₁ : shared κ' i j 0 κ'.1 ≤ (spanAt κ' i.val:ℤ) := shared_span _ _ _ _
    omega
  intro j z
  rw [meetAt_replay,meetAt_replay]
  exact w _ z

end NR15.Small.Screen.Dual.Terminal
