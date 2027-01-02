import NR15.Visible.Axis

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


local notation "κ₁" => Prod.fst (Prod.fst (hot_output solver D))
variable {cell : Fin n → Fin n}

def SensedAt (Z : Finset (Fin n)) (D : Data F) (book : Layout p S n) (α : Spin.Structure (Fin n))
    (J : Matrix (Fin n) (Fin n) F) (side : Fin n → Bool) :=
  ∀ {j b γ m} [NeZero m] {e : Fin m ↪ Fin n},
    Focus D book α J side j γ b (D.ids j) e → D.cool j ≠ true → ListeningAt Z D book J j e

theorem Prepared.crowded_hot (t : Prepared D book α J side)
    (issuer : Issuer F) (h : HotSolves solver)
    (u : Glue.RowFirst n D.lit) (s : side = rowBits n D.file.rows)
    (w : Normal n D.file) (q : ∀ i, D.start n i ≤ D.old n i + 8)
    (c : ∀ i j, α.together i j → cell i = cell j)
    (a₀ : revisedAt n D ⊆ Z) (v : SensedAt Z D book α J side) :
    NR15.Exception.Crowded κ₁ (hotSet D α Z) cell 2000 := by
  apply crowded_of_each
  intro x l
  by_cases g : ∃ k < (κ₁).1, (orderTag n κ₁).zone k x
  · obtain ⟨k,a,b⟩ := g
    obtain ⟨γ,d,r,z,e₀,_⟩ := t.at_hot issuer h k a b
    obtain ⟨j,e,f⟩ := t.at_root r z
    let : NeZero (D.ids j).1.1 := ⟨f.nonempty.ne'⟩
    have r₁ := f.in_hot l e₀
    refine f.large_bound issuer h ?_ c r₁ l e₀
    rw [f.inside_eq r₁]
    exact f.assess u h s w q a₀ (v f r₁)
  exact atMost_free g


def Supplied (Z : Finset (Fin n)) (D : Data F) (book : Layout p S n) (α : Spin.Structure (Fin n))
    (J : Matrix (Fin n) (Fin n) F) (side : Fin n → Bool) : Prop :=
  ∃ R : Fin n → Fin n → Prop, ∃ P Y A,
    (∀ k b c, R (book.leg (k,b)) (book.leg (k,c))) ∧
    Kept (Listening R (↑Z) (orderTag n D.file.tape).Known)
      true 0 α (D.old n) P (Branched.signs side) Y A ∧ RawAt α A J

theorem Supplied.hears (h : Supplied Z D book α J side) :
    SensedAt Z D book α J side := by
  obtain ⟨R,P,Y,A,a,c,w⟩ := h
  intro j b γ m _ e f _ V τ l H z
  obtain ⟨T,B,y,g⟩ := at_component f.root c w
  obtain ⟨_,_,_,_,u⟩ := component f.root (quiet c) w f.ready.layout.closed
  have a₀ (i j : Fin m) (h : Recording.label τ i = Recording.label τ j) : R (e i) (e j) := by
    obtain ⟨s,u⟩ := l.named i
    obtain ⟨t,v⟩ := l.named j
    rw [u,v,(Gauge.names τ i j).mp h]
    exact a _ _ _
  obtain ⟨_,_,l₀,t₀⟩ := f.task
  have t := f.input l₀ t₀
  have size : 0+γ.nodes ≤ (orderTag m (localInput D j).file.tape).count :=
    by rw [Nat.zero_add,← f.count];exact le_rfl
  have odd : ∀ i, Branched.signs side i % 2 = 1 := by
    intro i
    unfold Branched.signs
    split <;> decide
  obtain ⟨η,Q,G,v,k,_,r⟩ := f.clip.listened a₀
    (S':=↑(inside Z e)) (fun i => inside_iff i) y f.full.size.subset odd
      (Nat.add_zero _).symm size
  obtain ⟨f₀,_⟩ := entire f.full v
  rw [t.signs] at k
  refine heard (τ:=τ) (y:=(localInput D j).file) k (f.count.trans v.nodes.symm)
    f₀ ?_ ((l.closed v).mpr u) t.cost z
  intro i j h
  rw [g.sub f.full r]



end NR53.Repair.Actual.Forest.Review
