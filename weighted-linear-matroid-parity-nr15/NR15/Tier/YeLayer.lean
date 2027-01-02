import NR15.Tier.YdCut
import NR15.Tier.YcBook
import NR15.Tier.YcPair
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


open NR15.Vote NR15.Canopy
variable {Λ : ℤ} {z'₀ : Route F n (Fin n)} {v₂ : Route F n (Fin n)}
local notation "ss" => checkpoints (Prod.fst vs)
local notation "ct" => Cutoff r₀ r₁ c₀ (Refill.File.count file) (Prod.fst κ') G ss μ Λ


theorem Stitched.cutoff (a : Old.Source τ file true β π p init J C W)
    (c : Old.Scene τ file true β p init J C W vs.1 form₀)
    (v : Wide n file.tape)
    (x : Stitched δ₀ τ file β p init J C W κ' π' p' G)
    (b : Sparse.Listed n file.rows file vs)
    (b' : Indexed n file.rows κ' vs')
    (u : Tinted n file.rows file.tape vs) (u' : Tinted n file.rows κ' vs')
    (s : Season r₀ z'₀ v₂ r₁ c₀ file.count k κ'.1 π init δ₀ G ss μ Λ)
    (t : Rated file n) (r : Sorted n file.tape) (r' : Sorted n κ')
    (low : ∀ k < κ'.1, HalfOpen r₁ k) : ct := by
  have t' := x.rated a b'
  have d := s.nonneg.trans s.slack
  have h (i) := x.loose_bound a c v d s.slack b b' u u' μ i s.coat.final
  refine ⟨s.old,s.coat.final,s.ok,d,?_,fun i => (h i).1,fun i => (h i).2⟩
  exact Vote.paired (x:=file) (y:=file₁) s t t' r r' (c.low rfl) low x.pair.local_pair

theorem Stitched.act (a : Old.Source τ file true β π p init J C W)
    (x : Stitched δ₀ τ file β p init J C W κ' π' p' G)
    (s : ct) :
    ∃ (γ : Spin.Structure (Fin n)) (D : Matrix (Fin n) (Fin n) F)
      (M : (Fin n → F) →ₗ[F] (Fin n → F)),
      Old.Source τ file₁ true γ π' p' π' (transport G J) (transport D C) M ∧
      NR15.Radius.Window p p' D δ₀ ∧ Pulls D M (relabel W G) ∧
      D = (bill r₀ r₁ κ'.1 ss μ Λ)⁻¹ * G * bill r₀ r₀ file.count ss μ Λ := by
  obtain ⟨γ,D,M,y,b,f⟩ := x.outcome a
  exact ⟨γ,D,M,y,b,f,s.action rfl rfl (basis_link a y f)⟩

end NR15.Small.Screen.Dual.Terminal
