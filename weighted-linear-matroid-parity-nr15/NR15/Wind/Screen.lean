import NR15.Cedar.Known
import NR15.Wind.Core
import NR15.Cedar.Unique
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Forest.Review

open Finset Matrix Module Skew Front Wedge Wedge.Spin Phys Classical
open Phys.Reader Branched Branched.Refill Postorder Postorder.Split Contacts.Remap Observed
variable {F : Type} [Field F] [DecidableEq F] {n m c l k o d i j a b : ℕ}
  {ι : Type*} {T : ι → ℝ} {Q : ι → ℕ}
  {y : Refill.File F} {vr : Fast.Ranges} {labels : Mem ℕ} {fees : Mem ℤ}
  {e : Fin m ↪ Fin n} {κ : Replace.Packet F}
variable {α β γ ω : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ}
  {Y : FamilyOut F (Fin n)} {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r₀ : Bool} {x z : Fin n}
variable [NeZero n] [NeZero m]
variable {v : Addresses} {w : Mem Bool} {g : Flip.Board F} {side : Fin n → Bool}
  {J : Matrix (Fin n) (Fin n) F}
variable {r p h : ℕ} {S : Selection r} {V U : Selection p} {book : Layout p S n}
  {τ : Reprice.Task (↥V) m} {w' : Fin p → ℤ} {L : Prices r h} {init : Fin n → ℤ}
  {mates : Mem ℕ}
open Gauge Wedge.Spin.Crop Phys.Uncut Phys.Uncut.Timeline.Track
variable {issuer : Issuer F} {δ : ℝ} {solver : Sparse.Input F → Sparse.Stage F}
  {result : Sparse.Stage F} {D : Data F}
open NR15.Small.Screen.Dual.Terminal NR15.Radius
open Branched.Reduce.Peel

open NR15.Small.Screen.Dual.Forecast.Sprint NR15.Vote
local notation "xp" => problem D j (Data.blocks D j) (Data.ids D j)
local notation "yp" => solver (problem D j (Data.blocks D j) (Data.ids D j))
local notation "μ₀" => fun (i : Fin n) => D.old n i ≠ D.start n i
local notation "μ₁" => fun (i : Fin m) => D.old n (e i) ≠ D.start n (e i)
local notation "Λ" => 8 * ((Data.demand D j : ℕ) : ℤ)
set_option maxHeartbeats 900000

open Branched.Rescan.Renew




namespace Prepared
variable (t : Prepared D book α J side)
include t

theorem locate_slot {k : ℕ} (v : k < (hot_nextPage n solver D).count) :
    ∃ γ b, Root α 0 γ b ∧ 0 < γ.nodes ∧
      ∃ r < offsetSize (hot_shift solver D) b γ, k = hot_shift solver D b + r := by
  have m := t.hot_maps (solver:=solver)
  have h : k < hot_shift solver D (0+α.nodes) := by
    rw [Nat.zero_add,← t.size,m.2.2]
    exact v
  obtain ⟨γ,b,r,z,a,l⟩ := Glue.root_at_image (m.2.1.trans_le (Nat.zero_le k)) h
  exact ⟨γ,b,r,z,Glue.root_number a l⟩

theorem dense (iss : Issuer F) (u : Glue.RowFirst n D.lit) (h : HotSolves solver)
    (s : side = rowBits n D.file.rows) (w : Normal n D.file)
    (d₀ : Tinted n D.file.rows D.file.tape D.runs)
    (q : ∀ i, D.start n i ≤ D.old n i + 8) :
    let E := hot_nextPage n solver D
    NR15.Cedar.Legal n E.tape → Wide n E.tape ∧ NR15.Cedar.Distinct n E.tape := by
  intro E law
  constructor
  · intro k p
    obtain ⟨γ,b,r,z,a,l,rfl⟩ := t.locate_slot (solver:=solver) p
    obtain ⟨j,e,f⟩ := t.at_root r z
    let : NeZero (D.ids j).1.1 := ⟨f.nonempty.ne'⟩
    exact (f.sound iss u h s w d₀ q).large a l
  intro k p l v e m
  obtain ⟨i,x,_⟩ := law.named k p
  obtain ⟨γ,b,r,z,a,g,rfl⟩ := t.locate_slot (solver:=solver) p
  obtain ⟨ω,c,r',_,a',g',rfl⟩ := t.locate_slot (solver:=solver) v
  have p₀ := t.hot_new_part iss h r g i x
  have p₁ := t.hot_new_part iss h r' g' i ((Set.ext_iff.mp e i).mp x)
  obtain ⟨rfl,rfl⟩ := r.unique_axis t.tagged.apart r' p₀ p₁
  obtain ⟨j,_,f⟩ := t.at_root r z
  let : NeZero (D.ids j).1.1 := ⟨f.nonempty.ne'⟩
  exact (f.sound iss u h s w d₀ q).unique a g a' g' e m

end Prepared

end NR53.Repair.Actual.Forest.Review
