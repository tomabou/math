import NR15.Root.MdGuided
import NR15.Root.MdUnder
import NR15.Root.MdTopLevel
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Tidy
open NR15.Hull NR15.Filtered NR53.Skew
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u r : ℕ} [NeZero n]
  {i j : Fin n} {V : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {m : Mem Bool} {Z : List (Fin n)} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}

open NR53.Wedge.Spin.Deferred.Ledger NR53.Wedge.Spin.Fold
open NR53.Phys.Reader.Collect NR53.Phys.Reader.Collect.Balance NR53.Front.Pile
open NR15.Root.Slice NR53.Branched.Reduce
local notation "pt" => NR53.Postorder.Split.cut
variable {o : ℕ}

open NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested NR15.Root.Mid
variable {γ : Upper (Fin n)} {ρ : Fin n → Fin n} {χ : Fin n → Bool}

open NR53.Branched.Rescan.Period NR53.Branched.UpperFile
open NR53.Postorder.Split.Pages.LocalPath NR53.Wedge.Recover
open NR53.Wedge.Spin.Deferred.Nested.Cut

open NR53.Wedge.Spin.Deferred.Nested.Cut.Lens
open NR15.Root.Needles
variable {z : Lens F}
local notation "idx" => NR53.Wedge.Spin.Deferred.Nested.Cut.Lens.rank

open NR15.Tier.Track
variable {c₀ : ℕ → Option ℤ} {w : Set (Fin n) → Prop}
local notation "old₀" => orderTag n κ
local notation "new₀" => orderTag n (clip n κ m)

variable {b₀ m₀ : Mem Bool} {M : ℕ} {V₀ : Grid F}
local notation "χ₀" => fun i : Fin n => b₀ i.val
local notation "high" => heavy n κ b₀ (sort N H a)
local notation "low" => fun k => ¬high k
local notation "book" => shelf n κ D p₀ m
local notation "view" => clip n κ m
local notation "guide" => Data.thin (book)
structure Invoice (n : ℕ) (κ : Replace.Packet F) (μ : Fin n → Prop) (b : ℕ) : Prop where
  amount : ∃ Z : List (Fin n), (∀ i, μ i → i ∈ Z) ∧
    ∀ c, Touches (orderTag n κ) c {i | i ∈ Z} →
      ∑ k ∈ range κ.1, NR15.Height.tally (orderTag n κ) c k ≤ (b:ℤ)

structure Maid (n N H a M : ℕ) [NeZero n] (κ : Replace.Packet F)
    (D : Postorder.Split.Table) (p₀ : Mem ℕ) (b : Mem Bool) : Prop
    extends Slice.Layout n N H H M κ D p₀ b where
  nearby : Nearby (Bands.colors n b) κ D
  scale : 4*a+14 ≤ H
  visible : ∃ γ ρ π p Q U,
    Upper.Kept (orderTag n κ).Known true 0 γ ρ π p (signs (Bands.colors n b)) Q U ∧
      κ.1 = γ.nodes ∧ Ripe γ ∧ Deep (big (sort N H a) (Bands.colors n b)) γ

def mask (n N H a : ℕ) (κ : Replace.Packet F) (D : Postorder.Split.Table) (b : Mem Bool) :=
  Slice.Raw.complement κ.1 (tags (scaleAt n κ b D (sort N H a)))

theorem upper_iff (v : Raw n χ κ D p₀) (k : ℕ) (u : k < κ.1) :
    mask n N H a κ D b₀ k = true ↔ ¬heavy n κ b₀ (sort N H a) k :=
  (v.picked_low (b₀:=b₀) (y₀:=sort N H a)).reads _ u

theorem calm (e : Maid n N H a M κ D p₀ b₀)
    (f : ∀ i, m₀ (Fin.val i) = true ↔ μ i)
    (u : Invoice n κ μ s) (p : (4*a+14)*s ≤ H*Q) (w : m = mask n N H a κ D b₀) :
    Match.Calm n N H (4*a+14) Q b₀ (view) (guide) (book).positions μ m₀ := by
  have y := e.toLayout
  obtain ⟨γ,ρ,π,p₁,T,E,g,h,z,t⟩ := e.visible
  have b (k : ℕ) (q : k < κ.1) : m k = true ↔ ¬high k := w.symm ▸ upper_iff e.raw k q
  have d : (guide).1 ≤ D.1 := rank_le _ _
  have a₀ : (view).1 ≤ κ.1 := rank_le _ _
  have s₀ := trimmed (m:=m) e.raw.sound
  refine ⟨y.rank,d.trans y.runs,y.cols,d.trans (y.runs.trans y.room),a₀.trans e.slots,
    by omega,e.scale,depth e.raw b (fun i => low_slope e.raw e.nearby y.pos i a H) μ,s₀,f,?_,?_⟩
  · intro k q
    have u := (listed m (show k < idx m κ.1 from q)).1
    have w : ((view).2.1.2 k).1 = (κ.2.1.2 (pos m κ.1 k)).1 := congrArg Prod.fst (flag q)
    have p : ((view).2.1.2 k).1 < n := w.trans_lt ((e.raw.tape.addr _ u).trans_lt (Fin.isLt _))
    simp [Old.pin,p]
  obtain ⟨α,q,T₁,E₁,_,d₁,h₁⟩ := pruned (w:=big (sort N H a) (Bands.colors n b₀)) b
    (upward ..) g t z (sign_odd _) (by rw [Nat.zero_add,h])
  have d₂ : (view).1 = α.nodes := by
    change idx m κ.1 = α.nodes
    simpa only [Nat.zero_add,← h,show idx m 0 = 0 from rfl] using d₁
  obtain ⟨Y,f₁,l⟩ := u.amount
  have k : Down n κ (fun k => m k = true) := by
    intro k v l y z h
    exact (b _ v).mpr (down k v l y z ((b _ y).mp h))
  exact ⟨α,π,q,T₁,E₁,Y,s,h₁,d₂,f₁,limited e.raw k h₁ d₂ l,p⟩

theorem step_eq (p : k < κ.1) (s : m k = true) :
    Reel.step n (view) (idx m k) = Reel.step n κ k := by
  have pin : Old.pin n (view) (idx m k) = Old.pin n κ k := by
    simp [Old.pin,flag_exact p s]
  have col : (new₀).col (idx m k) = (old₀).col k := by
    funext i
    change rectangle (idx m κ.1) n (view).2.2 (idx m k) i.val =
      rectangle κ.1 n κ.2.2 k i.val
    rw [rectangle_in _ (saved_at p s).1 i.isLt,rectangle_in _ p i.isLt,col_exact p s]
  rw [Reel.step,Old.delta,pin,col];rfl

theorem charge_eq (u : k ≤ κ.1) (μ : Fin n → Prop) :
    chain (Reel.step n (view)) (Reel.flagged (view) μ) (idx m k) =
      chain (Reel.step n κ) (fun k => m k = true ∧ Reel.flagged κ μ k) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have q := ih (Nat.le_of_succ_le u)
    rcases eq_or_ne (m k) true with b|b
    · have f : Reel.flagged (view) μ (idx m k) ↔ Reel.flagged κ μ k := by
        rw [Reel.flagged,zone_exact (κ:=κ) u b];rfl
      rw [rank_yes _ _ b,Filtered.chain,Filtered.chain,q,step_eq u b,f,
        and_iff_right b]
    rw [rank_no _ _ b,Filtered.skipped (h:=fun r => b r.1)]
    exact q

end NR15.Root.Tidy
