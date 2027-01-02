import NR15.Tier.XbPrefix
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




theorem page_leaf (e : ChildrenAt τ q a κ β K D M W π p P color)
    (h : Formation q s P d times color f K)
    (lab : ∀ i, labels i.val = (Recording.label τ i).val)
    (prices : ∀ i, π i = fees i.val)
    (c : Mem F) (α : ℤ) (L : ℕ) :
    leafPrice n (localInput (emptyPage n a labels fees κ) c α L) = π := by
  have b := e.corrected h
  obtain ⟨T,A₀,H₀,k,v,l,o,_,u⟩ := b.saved
  obtain ⟨γ,T',g,G₀,t,j⟩ := read_page k b.size o b.pairs e.toll lab prices
  let y := page n a labels fees κ (memo n a κ (forestForm H₀ A₀))
  have m : PageProof y τ false β T A₀ H₀ (Uncut.change (adjusted s d K f) W)
      (transport D (adjusted s d K f)) π p g G₀ := by
    refine ⟨rfl,e.rows,b.full,k.taped.built,o,l,read_memo (k.routes b.size o).2,u,?_,γ,T',t,?_⟩
    · rw [v,e.link.change]
    rw [u] at j
    exact j
  rw [← skim_input _ _ _ _ _ (memo n a κ (forestForm H₀ A₀))]
  exact m.leaf_eq c α L

theorem laid_leaf (h : Segment rr color o l s)
    (v : Laid τ rr o l s a color κ π p G z)
    (w : Point τ rr a color init o κ π p G) :
    leafPrice n z = π := by
  obtain ⟨β,M,e⟩ := w.table
  have g := e.replace (only_inside (joins h).merge)
  unfold Laid at v
  change leafPrice n (Uncut.thin z) = π
  rw [v.run.input]
  exact page_leaf g h.formation (fun i => pad_axis _ _ i) (fun i => (pad_axis _ _ i).symm) _ _ _

end NR15.Small.Screen.Dual.Forecast.Sprint
