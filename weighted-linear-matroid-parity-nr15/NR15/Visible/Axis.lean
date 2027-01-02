import NR15.Visible.Inside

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
local notation "shift₁" => hot_shift solver D
variable {cell : Fin n → Fin n}

theorem Focus.large_bound (f : Focus D book α J side j γ b (D.ids j) e)
    (issuer : Issuer F) (h : HotSolves solver)
    (w : Each (page (solver (localInput D j))).tape (inside Z e))
    (c : ∀ i j, α.together i j → cell i = cell j)
    (r : D.cool j ≠ true) (l : x ∈ Z) (t : x ∈ γ.zone) :
    AtMost κ₁ Z cell x := by

  obtain ⟨a,y⟩ := f.hot_stored issuer h r
  rw [f.full.size] at t
  obtain ⟨i,rfl⟩ := t
  have g (j : Fin m) : cell (e j) = cell (e i) :=
    c _ _ (f.root.one _ (active e f.full.size _) _ (active e f.full.size _))
  obtain ⟨B,q,z,v⟩ := w i (inside_iff i |>.mpr l)
  refine ⟨B.image (shift₁ b+·),?_,?_,?_⟩
  · refine card_image_le.trans (z.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)))
    apply card_le_card_of_injOn e
    · exact fun j t => mem_filter.mpr ⟨(inside_iff j).mp t,g j⟩
    exact e.injective.injOn
  · intro k u
    obtain ⟨o,p,rfl⟩ := mem_image.mp u
    have s := mem_range.mp (q p)
    rw [pasted_pin a.tape ((f.hot_trace issuer h).2.pins _ s) s]
    exact g _
  intro A l t
  have e₀ (k : ℕ) (u : k < (κ₁).1) (w : (orderTag n κ₁).zone k (e i)) :
      ∃ o < (page (solver (localInput D j))).tape.1, k = shift₁ b + o := by
    obtain ⟨ω,d,s,_,l,v⟩ := f.ready.at_hot issuer h k u w
    obtain ⟨rfl,rfl⟩ := f.root.unique_axis f.ready.tagged.apart s (active e f.full.size _) l
    rw [y] at v
    exact v
  exact (lifted_card (Z:=Z) a.tape i e₀ A l t B).trans
    (v _ (mem_filter.mpr ⟨mem_univ _,l⟩) _)



def hotSet (D : Data F) (α : Spin.Structure (Fin n)) (Z : Finset (Fin n)) :=
  Z.filter fun x => x ∈ revisedAt n D ∨
    ∃ γ b, Root α 0 γ b ∧ x ∈ γ.zone ∧ ∃ i ∈ γ.zone, i ∈ revisedAt n D

theorem hotSet_cover (a : revisedAt n D ⊆ Z) : revisedAt n D ⊆ hotSet D α Z :=
  fun _ h => mem_filter.mpr ⟨a h,.inl h⟩

theorem hotSet_le :
    (hotSet D α Z).card ≤ Z.card := card_le_card (filter_subset _ _)

theorem Focus.in_hot (f : Focus D book α J side j γ b (D.ids j) e)
    (l : x ∈ hotSet D α Z) (m : x ∈ γ.zone) : D.cool j ≠ true := by
  intro s
  rcases (mem_filter.mp l).2 with h | ⟨η,d,a,u,i,v,y⟩
  · exact (mem_filter.mp h).2 (f.cold s _ m)
  obtain ⟨rfl,rfl⟩ := f.root.unique_axis f.ready.tagged.apart a m u
  exact (mem_filter.mp y).2 (f.cold s _ v)

theorem Focus.inside_eq (f : Focus D book α J side j γ b (D.ids j) e)
    (r : D.cool j ≠ true) : inside (hotSet D α Z) e = inside Z e := by
  obtain ⟨x,l,k⟩ := f.hot r
  ext i
  rw [inside_iff,inside_iff]
  refine ⟨fun h => (mem_filter.mp h).1, fun h => mem_filter.mpr ⟨h,.inr ?_⟩⟩
  exact ⟨γ,b,f.root,active e f.full.size _,x,l,mem_filter.mpr ⟨mem_univ _,k⟩⟩


end NR53.Repair.Actual.Forest.Review
