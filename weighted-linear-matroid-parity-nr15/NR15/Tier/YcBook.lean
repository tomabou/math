import NR15.Tier.XvCost
import NR15.Tier.XtAgree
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
variable {μ : Fin n → Prop} {bit bit' : ℕ → Bool} {k m : ℕ}


open NR15.Vote

theorem old_basis (a : Old.Source τ file r β π p init J C W) :
    Old.basis n file.tape file.count = W := by
  obtain ⟨T,A,H,z,v,_⟩ := a.book.saved
  exact (final_basis z.taped a.book.size).trans v

theorem basis_link (a : Old.Source τ file r β π p init J C W)
    (v : Old.Source τ file₁ true β' π' p' π' (transport G J) (transport D C) M)
    (p₀ : Pulls D M (relabel W G)) :
    Pulls D ((r₁).basis κ'.1) (relabel ((r₀).basis file.count) G) := by
  change Pulls D (Old.basis n (file₁).tape (file₁).count)
    (relabel (Old.basis n file.tape file.count) G)
  rw [old_basis v,old_basis a]
  exact p₀

theorem Stitched.rated (a : Old.Source τ file r β π p init J C W)
    (x : Stitched δ₀ τ file β p init J C W κ' π' p' G)
    (b' : Indexed n file.rows κ' vs') :
    Rated file₁ n := by
  obtain ⟨γ,D,M,_,_,_,_,_,_,_,e,y⟩ := x.pending
  rw [y.full] at e
  have l : Fast.Good file₁ vs' := b'.good _ _
  have r := Sparse.listed (y:=file₁) y rfl l
  exact rating e (fun i => (pad_axis _ _ i).symm) r.pivot

end NR15.Small.Screen.Dual.Terminal
