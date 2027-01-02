import NR15.Tier.TyLine
import NR15.Tier.SrBank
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


def offset (h : Handle F) (i : ℕ) :=
  if i = h.pin then 0 else (h.1.2 (h.index+1) i).1.2 - (h.1.2 h.index i).1.2 + h.length

def hint (h : Handle F) : March.Hint :=
  (h.pin,h.length,tab 0 h.file.width (offset h))

theorem pay_hint (x : ι → Handle F) (v : Budget time)
    (e : ∀ i, ((x i).file.width:ℝ) ≤ time i) :
    Paid F x (fun i => hint (x i)) time := by
  have h := Fixed.var (F:=F) (X:=Handle F)
  have z := Fixed.var (F:=F) (X:=Handle F × ℕ)
  have t : Fixed F (fun x : Handle F => x.file.width) := by circuit
  have l := Run.TierCompiler.integer (fix_clock h).snd
  have m := z.fst.fst.snd
  have q := ((m.get (z.fst.snd.inc (.num 1))).get z.snd).fst.snd
  have p := ((m.get z.fst.snd).get z.snd).fst.snd
  have j := Fixed.by_test (z.snd.eq (fix_pin z.fst)) (.int 0) ((q.minus p).plus (z.fst.seq l))
  exact ((fix_pin h).paid x v).pair ((l.paid x v).pair (t.payTab (.int 0) j x v e))

theorem hint_ok (f : DataAt τ file vs disp init form₀) (v : k < vs.1.1) :
    March.HintOk (hint h₀) s₀ d₀ L₀ := by
  have e : ((h₀).length:ℤ) = L₀ := by
    rw [f.list.elapsed v (Recording.label τ) form₀,Route.limit_eq]
  have h : Segment r₀ c₀ o₀ l₀ s₀ := f.flow.interval v
  refine ⟨f.list.address v,e,?_⟩
  intro i
  have big : i.val < (h₀).file.width := i.isLt.trans_eq f.list.width.symm
  have p : ((h₀).1.2 k i.val).1.2 = (r₀).price o₀ i := by
    change (Fast.sample file vs k i.val).1.2 = _
    rw [f.list.good.sample_at big v.le];rfl
  have q : ((h₀).1.2 (k+1) i.val).1.2 = (r₀).price (o₀+l₀) i := by
    change (Fast.sample file vs (k+1) i.val).1.2 = _
    rw [f.list.good.sample_at big v,f.list.endAt v];rfl
  change tab 0 _ (offset h₀) i.val = _
  rw [tab_in _ _ big,offset,f.list.address v]
  by_cases y : i = s₀
  · rw [ite_eq_left (congrArg Fin.val y),y,h.root_zero]
  rw [ite_eq_right (mt Fin.val_inj.mp y)]
  change ((h₀).1.2 (k+1) i.val).1.2 - ((h₀).1.2 k i.val).1.2 + (h₀).length = _
  rw [p,q,e,h.price,outerPrices,ite_eq_right y];omega

end NR15.Small.Screen.Dual.Forecast.Sprint
