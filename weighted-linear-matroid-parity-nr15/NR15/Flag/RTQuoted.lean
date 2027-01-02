import NR15.Flag.RTCharges

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.RT
open NR15.Radius NR15.Height NR15.Tier.Track
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Old
open Matrix Finset Skew Wedge Phys Front Classical
variable {F Y : Type} [Field F] {n : ℕ} {i j s : Fin n}
  {o b k m : ℕ} {K C D J : Matrix (Fin n) (Fin n) F}
  {W M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {color : Fin n → Bool} {v x : Fin n → F} {P d : Fin n → ℤ}
variable {u : Route F n Y}
open Wedge.Spin Phys.Reader Branched Phys.Reader.Collect.ByOwner
variable {X : Type} [Fintype X] {τ : Reprice.Task X n} {a : ℕ} [DecidableEq F]
  {π p σ : Fin n → ℤ} {κ : Replace.Packet F} {β : Spin.Structure (Fin n)}
  {z : Cabinet F} {T : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r : Bool} {root : Fin n → Fin n}
variable [NeZero n] {y : Refill.File F} {L : Set (Fin n)} {l : ℤ}
  {H₀ : Form F (Fin n → F)} {labels : Mem ℕ} {fees : Mem ℤ}

variable {α γ : Spin.Structure (Fin n)} {T' : FamilyOut F (Fin n)}
  {B₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {π' p' σ' : Fin n → ℤ} {chk : Check F (Fin n)} {Y₀ : Set (Fin n)}
  {F₀ : Form F (Fin n → F)} {G : Matrix (Fin n) (Fin n) F}


variable {Z Z' : List (Fin n)} {init : Fin n → ℤ} {cuts : Postorder.Split.Table}
  {S : Finset (Fin n)}
local notation "r₀" => Old.replay τ y H₀
local notation "c₀" => rowBits n (Refill.File.rows y)

structure Quoted (u : Route F n Y) (m : ℕ) (κ : Replace.Packet F) : Prop where
  area : ∀ k < m, u.zone k = Old.area n κ k
  price : ∀ k < m, beginAt (orderTag n κ) k = u.price k (u.top k)
  length : ∀ k < m, lengthAt (orderTag n κ) k = (u.dur k:ℤ)
  pin : ∀ k < m, Old.pin n κ k = u.top k

theorem quoted (h : Old.Source τ y r α π p init J C W) (H₀ : Form F (Fin n → F)) :
    Quoted (Old.replay τ y H₀) y.count y.tape := by
  obtain ⟨T,B,H,q,_,_,d,_⟩ := h.book.saved
  have z := (q.routes h.book.size d).1
  have x (k) (b : k < y.count) :
      Piece y (forestForm H B) c₀ r k :=
    pieces z (by intro j a;omega) (fun i _ => h.cost i) (fun _ _ => rfl)
      (Nat.zero_le _) (by rw [Nat.zero_add,← h.book.size];exact b)
  refine ⟨fun _ _ => rfl,?_,?_,fun _ _ => rfl⟩
  · intro k b
    rcases x k b with ⟨e,w,_,_,_,a,_⟩
    change _ = y.price n k (Old.pin n y.tape k)
    rw [known_pin (κ:=y.tape) e,w _ a]
    exact e.base
  intro k b
  rcases x k b with ⟨e,_,_,_,a,_⟩
  change ((Refill.tag y n).flags k).2.2.2.1 =
    (((Refill.tag y n).flags k).2.2.2.1.toNat:ℤ)
  rw [e.time,Int.toNat_of_nonneg a.le]

theorem Quoted.height (h : Quoted u m κ) (b : k ≤ m) (i : Fin n) :
    age (orderTag n κ) i k = u.tall k i := by
  apply sum_congr rfl
  intro j t
  have b₁ := (mem_range.mp t).trans_le b
  rw [h.area _ b₁,h.length _ b₁]
  exact if_congr Iff.rfl rfl rfl

theorem Quoted.level (h : Quoted u m κ) (b : k < m) (i : Fin n) (t : ℤ) :
    t ∈ levels (orderTag n κ) i k ↔ t-u.tall m i ∈ interval u m i k := by
  rw [levels,interval,mem_Icc,mem_Icc,h.height b.le,h.price _ b,h.length _ b,front,crown]
  omega

theorem Quoted.costs (h : Quoted u m κ) (b : k < m) (i : Fin n) (t : ℤ) :
    t + u.tall m i ∈ levels (orderTag n κ) i k ↔ t ∈ interval u m i k := by
  rw [h.level b,add_sub_cancel_right]


end NR15.Flag.RT
