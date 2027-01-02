import NR15.Root.MdSweep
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
structure LowInvoice (n : ℕ) (κ : Replace.Packet F) (μ : Fin n → Prop) (b N H a : ℕ) (lit : Mem Bool) : Prop where
  amount : ∃ Z : List (Fin n), (∀ i, μ i → i ∈ Z) ∧
    ∀ c, Touches (orderTag n κ) c {i | i ∈ Z} →
      (∀ k < κ.1, c k ≠ none → ¬heavy n κ lit (sort N H a) k) →
      ∑ k ∈ range κ.1, NR15.Height.tally (orderTag n κ) c k ≤ (b:ℤ)

theorem Invoice.low (h : Invoice n κ μ s) : LowInvoice n κ μ s N H a b₀ := by
  obtain ⟨Z,z,g⟩ := h.amount
  exact ⟨Z,z,fun c t _ => g c t⟩

theorem limited_low (v : Raw n χ κ D p₀) (a : Down n κ (fun k => m k = true))
    (e : Spin.Kept (new₀).Known true 0 α π P σ T E)
    (l : (clip n κ m).1 = α.nodes)
    (pick : ∀ k < κ.1, m k = true → ¬high k)
    (y : ∀ c, Touches (old₀) c {i | i ∈ Z} →
      (∀ k < κ.1, c k ≠ none → ¬high k) → ∑ k ∈ range κ.1, tally (old₀) c k ≤ (q:ℤ)) :
    Limited (new₀) α Z (q:ℤ) := by
  intro c g
  apply le_trans (tally_all v a le_rfl c)
  refine y _ ?_ (by
    intro k d p
    apply pick k d
    by_contra z
    exact p (ite_eq_right z))
  intro k d p
  have b : m k = true := by
    by_contra z
    exact p (ite_eq_right z)
  have t : idx m k < (clip n κ m).1 := (saved_at (show k < κ.1 from d) b).1
  have h₀ : c (idx m k) ≠ none := fun x => p ((ite_eq_left b).trans x)
  have h₁ := g _ t (fun i => zone_sub e (Nat.zero_le _) (by rw [Nat.zero_add,← l];exact t)) h₀
  obtain ⟨i,r,w⟩ := h₁
  exact ⟨i,r,(Set.ext_iff.mp (zone_exact (n:=n) (κ:=κ) (m:=m) d b) i).mp w⟩

theorem calm_low (e : Maid n N H a M κ D p₀ b₀)
    (f : ∀ i, m₀ (Fin.val i) = true ↔ μ i)
    (u : LowInvoice n κ μ s N H a b₀) (p : (4*a+14)*s ≤ H*Q) (w : m = mask n N H a κ D b₀) :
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
  exact ⟨α,π,q,T₁,E₁,Y,s,h₁,d₂,f₁,limited_low e.raw k h₁ d₂ (fun i v => (b i v).mp) l,p⟩

theorem arrange_low (e : Maid n N H a M κ D p₀ b₀)
    (f : ∀ i, m₀ (Fin.val i) = true ↔ μ i)
    (u : LowInvoice n κ μ s N H a b₀) (p : (4*a+14)*s ≤ H*Q) :
    Order n N H a M Q κ D p₀ b₀ μ m₀ :=
  ⟨⟨inferInstance,e.toLayout⟩,inferInstance,calm_low e f u p rfl⟩

end NR15.Root.Tidy
