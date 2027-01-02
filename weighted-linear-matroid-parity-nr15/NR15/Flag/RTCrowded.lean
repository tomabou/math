import NR15.Flag.RTCell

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


local notation "κ₁" => Prod.fst (Prod.fst (hot_output solver D))
local notation "shift₁" => hot_shift solver D
variable {cell : Fin n → Fin n}

theorem Prepared.at_hot (t : Prepared D book α J side) (issuer : Issuer F)
    (h : HotSolves solver) (k : ℕ) (u : k < (κ₁).1) (w : (orderTag n κ₁).zone k x) :
    ∃ γ b, Root α 0 γ b ∧ 0 < γ.nodes ∧ x ∈ γ.zone ∧
      ∃ o < offsetSize shift₁ b γ, k = shift₁ b + o := by
  have s := t.hot_maps (solver:=solver)
  have p : k < shift₁ (0+α.nodes) := by
    rw [Nat.zero_add,← t.size,s.2.2]
    exact u
  obtain ⟨γ,b,r,z,a,l⟩ := Glue.root_at_image (s.2.1.trans_le (Nat.zero_le k)) p
  obtain ⟨o,e,rfl⟩ := Glue.root_number a l
  exact ⟨γ,b,r,z,t.hot_new_part issuer h r e x w,o,e,rfl⟩

theorem Focus.sensed_bound (f : Focus D book α J side j γ b (D.ids j) e)
    (issuer : Issuer F) (h : HotSolves solver)
    (w : Each (page (solver (localInput D j))).tape (revisedOn D e))
    (c : ∀ i j, α.together i j → cell i = cell j)
    (l : x ∈ revisedAt n D) (t : x ∈ γ.zone) :
    AtMost κ₁ (revisedAt n D) cell x := by
  have r : D.cool j ≠ true := fun v => (mem_filter.mp l).2 (f.cold v _ t)
  obtain ⟨a,y⟩ := f.hot_stored issuer h r
  rw [f.full.size] at t
  obtain ⟨i,rfl⟩ := t
  have g (j : Fin m) : cell (e j) = cell (e i) :=
    c _ _ (f.root.one _ (active e f.full.size _) _ (active e f.full.size _))
  obtain ⟨B,q,z,v⟩ := w i (locally_marked i |>.mpr l)
  refine ⟨B.image (shift₁ b+·),?_,?_,?_⟩
  · refine card_image_le.trans (z.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)))
    apply card_le_card_of_injOn e
    · exact fun j t => mem_filter.mpr ⟨(locally_marked j).mp t,g j⟩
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
  exact (pasted_card a.tape i e₀ A l t B).trans
    (v _ (mem_filter.mpr ⟨mem_univ _,l⟩) _)

def Sensed (D : Data F) (book : Layout p S n) (α : Spin.Structure (Fin n))
    (J : Matrix (Fin n) (Fin n) F) (side : Fin n → Bool) :=
  ∀ {j b γ m} [NeZero m] {e : Fin m ↪ Fin n},
    Focus D book α J side j γ b (D.ids j) e → D.cool j ≠ true → Sensing D book J j e

theorem Prepared.crowded (t : Prepared D book α J side)
    (issuer : Issuer F) (h : HotSolves solver)
    (u : Glue.RowFirst n D.lit) (s : side = rowBits n D.file.rows)
    (w : Normal n D.file) (q : ∀ i, D.start n i ≤ D.old n i + 8)
    (c : ∀ i j, α.together i j → cell i = cell j)
    (v : Sensed D book α J side) :
    NR15.Exception.Crowded κ₁ (revisedAt n D) cell 2000 := by
  apply crowded_of_each
  intro x l
  by_cases g : ∃ k < (κ₁).1, (orderTag n κ₁).zone k x
  · obtain ⟨k,a,b⟩ := g
    obtain ⟨γ,d,r,z,e₀,_⟩ := t.at_hot issuer h k a b
    obtain ⟨j,e,f⟩ := t.at_root r z
    let : NeZero (D.ids j).1.1 := ⟨f.nonempty.ne'⟩
    have g : D.cool j ≠ true := fun y => (mem_filter.mp l).2 (f.cold y x e₀)
    exact f.sensed_bound issuer h (f.sensed u h s w q (v f g)) c l e₀
  exact atMost_free g

end NR53.Repair.Actual.Forest.Review

