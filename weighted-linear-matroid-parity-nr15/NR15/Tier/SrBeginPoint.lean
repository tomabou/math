import NR15.Tier.SrEndBill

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

open NR53.Phys.Reader.Collect.ByOwner

theorem begin_point (z : Built r β P p σ T A₀) (small : a ≤ n)
    (full : β.zone = Set.univ) (pair : respects (Recording.label τ) β)
    (cost : Tolls τ π) (sides : Twins (Recording.label τ) (tones n a))
    (rise : ∀ i, rr.price 0 i ≤ π i)
    (group : ∀ i j, rr.owner 0 i = rr.owner 0 j ↔ Recording.label τ i = Recording.label τ j)
    (beginning : rr.basis 0 = LinearMap.id)
    (blank : ∀ i j, Recording.label τ i = Recording.label τ j → rr.contact 0 i j = 0) :
    Point τ rr a (rowBits n a) π 0 (firstTape F n) π π 1 := by
  have r : Internal (rr.owner 0) (1 : Matrix (Fin n) (Fin n) F) := internal_id _
  have k : onChildren (rr.owner 0) (transport 1 (rr.contact 0)) = 0 := by
    rw [transport_one]
    ext i j
    by_cases d : rr.owner 0 i = rr.owner 0 j
    · rw [onChildren_same d];exact blank i j ((group i j).mp d)
    exact onChildren_diff d
  refine ⟨⟨bare β,LinearMap.id,small,cost,sides,fun i j e =>
    (group i j).mpr ((bare_pairs pair).2 i j e),r,isUnit_one,?_,?_,?_,0,?_⟩,?_⟩
  · intro i j v
    by_cases e : i = j
    · rw [e];exact rise j
    exact (v (Matrix.one_apply_ne e)).elim
  · exact internal_id _
  · rw [beginning];exact Pulls.ident _
  · rw [k];exact bare_book z a π full pair
  intro i
  simp [Collect.ByOwner.spanAt,partialSpan,Route.tall,firstTape]



theorem source_point (e : Old.Source τ file r β π p init J C W)
    (s : Scene τ file r β p init J C W cuts form₀) :
    Point τ (Old.replay τ file form₀) file.rows (rowBits n file.rows) init 0
      (firstTape F n) init init 1 := by
  obtain ⟨_,_,_,g,_⟩ := e.book.saved
  refine begin_point g.taped.built e.rows e.book.full e.book.pairs e.toll e.same ?_
    (fun _ _ => Iff.rfl) rfl ?_
  · intro i
    exact (e.cost i).symm.trans_le (e.rise i)
  intro i j b
  exact (congrFun (congrFun s.raw i) j).trans (e.empty i j b)

end NR15.Small.Screen.Dual.Terminal

