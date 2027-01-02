import NR15.Tier.TzChains
import NR15.Tier.TzLedger
import NR15.Tier.SrDeliver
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


structure Tour (n a : ℕ) (x : Sparse.Input F) (w : Sparse.Stage F) (b : ℕ) : Prop where
  shape : Sparse.Extent n a x.1.1
  size : x.1.2.1 = (n,a)
  path : ∃ (u : ℕ → Camp F) (t : ℕ → ℕ), u 0 = begin (prep x) x.2.2 ∧
    (∀ j < x.limit, Leg n a (prep x) j (u j) (u (j+1)) (t j)) ∧
    b = ∑ j ∈ range x.limit, t j ∧
    ((x.limit = 0 ∧ w = Sparse.Input.entry n a x) ∨
      (0 < x.limit ∧ ∃ z, Terminal.Licensed n a z ∧ (u x.limit).1.2 = Uncut.thin z ∧
        Vault.Good n a (u x.limit).2 z.2 ∧
        w = Terminal.dispatch n a x.file.root x.2.1 z ∧
        ∃ (Y : Type) (X : Type) (_ : Fintype X) (τ : Reprice.Task X n)
          (r : Route F n Y), ∃ o l s κ' π' p' G' z', Laid τ r o l s a (rowBits n a)
          κ' π' p' G' z' ∧ z = conclude z'))

theorem deliver (e : Old.Source τ file r β π p init J C W)
    (b : Extent n file.rows (file,vs)) (t : Fast.Good file vs) (l : file.root = canonical τ)
    (d : Displays file.rows J 0 disp) (g : Adjacent τ labels) (h : ∀ i, init i ≤ π i + 8) :
    ∃ w ticks, Tour n file.rows (Sparse.problem file vs disp labels init) w ticks ∧
      ValidOutput τ file β p init J C W w ∧ ticks ≤ hours file.rows (widthDiff π init) := by
  obtain ⟨H,s,f⟩ := dataAt e b t l d
  obtain ⟨u,q,a₀,j,x⟩ := chains e s f h le_rfl
  have limit := total_le (π:=π) q f (fun i h => (j i h).2)
  have legs := fun i h => (j i h).1
  rcases Nat.eq_zero_or_pos vs.1.1 with k | k
  · refine ⟨_,_,⟨f.extent,f.raw.size,u,q,a₀,legs,rfl,Or.inl ⟨k,rfl⟩⟩,?_,limit⟩
    have w := Sparse.begin_at τ file vs disp H init g
    have y : Sparse.Live τ file vs init H vs.1.1
        (Sparse.Input.entry n file.rows (Sparse.problem file vs disp labels init)) := by
      rw [k];exact w
    obtain ⟨_,_,_,_,_,_,z,t,j,y⟩ := y.current
    exact ⟨_,_,_,_,_,_,Gauge.conclude_run s z,t,j,y⟩
  obtain ⟨_,_,_,_,x,_,_,_,r⟩ := x
  obtain ⟨z,w,v,good,rfl,rfl,rfl,last⟩ := r k
  have y := x.math.check
  rw [f.flow.blocks.last] at y
  exact ⟨_,_,⟨f.extent,f.raw.size,u,q,a₀,legs,rfl,Or.inr
    ⟨k,z,w,v,good,rfl,_,X,inferInstance,τ,Old.replay τ file H,last⟩⟩,Terminal.dispatch_ok s y w g,limit⟩

end NR15.Small.Screen.Dual.Forecast.Sprint
