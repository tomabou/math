import NR15.Flag.RTSensed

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



open NR15.Flag.RT



variable {Z : Finset (Fin n)}

/-- The response certificate may mention more axes than the price change.
Only their intersection with the current component is needed. -/
def inside (Z : Finset (Fin n)) (e : Fin m ↪ Fin n) :=
  univ.filter fun i => e i ∈ Z

theorem inside_iff (i : Fin m) : i ∈ inside Z e ↔ e i ∈ Z := by simp [inside]

open NR15.Height
variable {φ : Replace.Packet F}
local notation "a₁" => orderTag n κ
local notation "a₂" => orderTag m φ


theorem lifted_card (u : Back.Inserted e a₁ a₂ d) (i : Fin m)
    (g : ∀ k < κ.1, (a₁).zone k (e i) → ∃ j < φ.1, k = d+j)
    (A : Finset (Fin n)) (l : e i ∈ A) (t : ℤ) (B : Finset ℕ) :
    (screen κ Z A (e i) t (B.image (d+·))).card ≤
    (screen φ (inside Z e) (univ.filter (fun j => e j ∈ A)) i (t-age a₁ (e i) d) B).card := by
  have w (k) (p : k ∈ screen κ Z A (e i) t (B.image (d+·))) :
      ∃ j < φ.1, k = d+j := by
    obtain ⟨a,b,c⟩ := mem_filter.mp p
    have q := mem_range.mp (mem_sdiff.mp a).1
    rw [← b] at l
    exact g k q (mem_filter.mp l).2
  apply card_le_card_of_injOn (fun k => k - d)
  · intro k b
    obtain ⟨j,r,rfl⟩ := w k b
    simp only [Nat.add_sub_cancel_left,Finset.mem_coe]
    obtain ⟨a,z,x⟩ := mem_filter.mp b
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_range.mpr r,
      fun h => (mem_sdiff.mp a).2 (mem_image_of_mem (d+·) h)⟩,?_,
      (pasted_level u i r t).mp x⟩
    rw [← z]
    ext l
    simp only [mem_filter,mem_univ,true_and,inside_iff,u.area _ r]
  intro k a l b y
  obtain ⟨j,r,rfl⟩ := w k a
  obtain ⟨k,s,rfl⟩ := w l b
  exact congrArg (d+·) (by simpa using y)


def ListeningAt (Z : Finset (Fin n)) (D : Data F) (book : Layout p S n) (J : Matrix (Fin n) (Fin n) F)
    (j : ℕ) (e : Fin m ↪ Fin n) : Prop :=
  ∀ {V : Selection p} {τ : Reprice.Task (↥V) m}, Placed book τ e →
  ∀ H₀, physical H₀ = J.submatrix e e →
    Seen (Recording.label τ) (inside Z e) ((D.old n) ∘ e) H₀
      (Old.replay τ (localInput D j).file H₀) (localInput D j).file.count

theorem Focus.assess (f : Focus D book α J side j γ b (D.ids j) e)
    (u : Glue.RowFirst n D.lit) (h : HotSolves solver)
    (s : side = rowBits n D.file.rows) (w : Normal n D.file)
    (q : ∀ i, D.start n i ≤ D.old n i + 8) (z₀ : revisedAt n D ⊆ Z) (v : ListeningAt Z D book J j e) :
    Each (page (solver (localInput D j))).tape (inside Z e) := by
  obtain ⟨V,τ,l,t⟩ := f.task
  have a := f.input l t
  obtain ⟨P,Y,A,j₁,r⟩ := f.ready.kept
  obtain ⟨T,B,y,z,g⟩ := component f.root j₁ r f.ready.layout.closed
  have m₀ := f.quota q
  have odd : ∀ i, Branched.signs side i % 2 = 1 := by
    intro i
    unfold Branched.signs
    split <;> decide
  obtain ⟨_,_,_,o,x⟩ := a.hot_history m₀ h l f.full f.count g z y odd
  refine each_history x o (fun i => q (e i)) ?_ (f.local_normal u s w).wide (v l)
  exact fun i p => (inside_iff i).mpr (z₀ (mem_filter.mpr ⟨mem_univ _,p⟩))



end NR53.Repair.Actual.Forest.Review
