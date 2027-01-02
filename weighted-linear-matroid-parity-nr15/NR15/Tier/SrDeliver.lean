import NR15.Tier.SrTrip

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Small.Screen.Dual.Forecast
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


theorem deliver (e : Old.Source τ file r β π p init J C W)
    (b : Extent n file.rows (file,vs)) (t : Fast.Good file vs) (l : file.root = canonical τ)
    (d : Displays file.rows J 0 disp) (g : Adjacent τ labels) :
    ∃ w ticks, Tour n file.rows (Sparse.problem file vs disp labels init) w ticks ∧
      ValidOutput τ file β p init J C W w := by
  obtain ⟨H,s,f⟩ := dataAt e b t l d
  obtain ⟨u,q,a₀,j,x⟩ := chains e s f le_rfl
  rcases Nat.eq_zero_or_pos vs.1.1 with h | h
  · refine ⟨_,_,⟨f.extent,f.raw.size,u,q,a₀,j,rfl,Or.inl ⟨h,rfl⟩⟩,?_⟩
    have w := Sparse.begin_at τ file vs disp H init g
    have y : Sparse.Live τ file vs init H vs.1.1
        (Sparse.Input.entry n file.rows (Sparse.problem file vs disp labels init)) := by
      rw [h];exact w
    obtain ⟨_,_,_,_,_,_,z,t,j,y⟩ := y.current
    exact ⟨_,_,_,_,_,_,Gauge.conclude_run s z,t,j,y⟩
  obtain ⟨_,_,_,_,x,_,r⟩ := x
  obtain ⟨z,w,v,rfl,rfl,rfl⟩ := r h
  have y := x.math.check
  rw [f.flow.blocks.last] at y
  exact ⟨_,_,⟨f.extent,f.raw.size,u,q,a₀,j,rfl,Or.inr ⟨h,z,w,v,rfl⟩⟩,Terminal.dispatch_ok s y w g⟩

end NR15.Small.Screen.Dual.Forecast
