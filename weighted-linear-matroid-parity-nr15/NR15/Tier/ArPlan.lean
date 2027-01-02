import NR15.Tier.RaEngine
import NR53.TieLabSpliceAddress
import NR15.Tier.RcHeaders
import NR53.BisectCost
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Hull
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u v r z x y : ℕ} [NeZero n]
  {i j : Fin n} {V : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {m : Mem Bool} {Z : List (Fin n)} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}
local notation "Γ" => orderTag n κ
local notation "zone" => Old.area n κ
local notation "tip" => Old.pin n κ
local notation "fin" => Runs.tip D
local notation "stamp" => level n κ
local notation "markedAt" => Reel.flagged κ μ
local notation "wt" => lengthAt (Γ)
local notation "costOf" => beginAt (Γ)
local notation "price0" => localAt (Γ) P


/-- The parameters of the block algorithm bound the number of pivot
runs. The packet itself can be much longer than the number of rows. -/
structure Space (n d N H : ℕ) (κ : Replace.Packet F) (D : Postorder.Split.Table) : Prop where
  positive : 0 < H
  rows : d ≤ n
  rank : d ≤ H*H
  tall : D.1 ≤ H*H
  cols : n ≤ N
  count : D.1 ≤ N
  length : κ.1 ≤ N

def HeightBound (κ : Replace.Packet F) (D : Postorder.Split.Table)
    (μ : Fin n → Prop) (H : ℕ) : Prop :=
  ∀ i, #((range D.1).filter fun t =>
    Reel.flagged κ μ (Runs.tip D t) ∧ i ∈ Old.area n κ (Runs.tip D t)) ≤ H

structure Given (n d N H Q : ℕ) [NeZero n] (κ : Replace.Packet F)
    (D : Postorder.Split.Table) (p₀ : Mem ℕ) (μ : Fin n → Prop) (m : Mem Bool) : Prop
    extends Space n d N H κ D where
  sound : Splice.Sound n (κ,D,p₀)
  bits : ∀ i : Fin n, m i.val = true ↔ μ i
  depth : HeightBound κ D μ H
  witness : ∃ α π p s T B Z,
    Kept (orderTag n κ).Known true 0 α π p s T B ∧ κ.1 = α.nodes ∧
    (∀ i ∈ α.zone, s i = Branched.signs (rowBits n d) i) ∧
    (∀ i : Fin n, μ i → i ∈ Z) ∧ Limited (orderTag n κ) α Z (Q:ℤ)

theorem pin_time (h : Kept (Γ).Known r₀ b α π σ P T E)
    {R : Fin n → ℤ} (e : Ends (Γ) R b α σ)
    (m : b + α.nodes ≤ κ.1) (a : b ≤ k) (v : k < b + α.nodes) :
    beginAt (Γ) k = localAt (Γ) R k (Old.pin n κ k) ∧ 0 < lengthAt (Γ) k := by
  induction h with
  | void | pair => simp [Spin.Structure.nodes] at v;omega
  | @merge o α β _ _ _ _ _ _ _ _ h f u w =>
    simp only [Spin.Structure.nodes,← Nat.add_assoc] at v m
    rcases lt_or_ge k (o+α.nodes) with t|t
    · exact u (e.left h f m) (by omega) a t
    exact w e.right m t v
  | @raise o α π p s _ _ l j V _ _ _ pos held _ _ _ _ _ _ _ x y =>
    simp only [Spin.Structure.nodes,← Nat.add_assoc] at v m
    have e₀ := e.raise x
    by_cases r : k = o+α.nodes
    · subst k
      have a₀ := x.base
      rw [Old.known_pin x]
      refine ⟨?_,?_⟩
      · exact a₀.trans (e₀ _ held).symm
      rw [lengthAt,x.time];exact pos
    exact y e₀ (by omega) a (by omega)
  | adjust _ _ t w => exact w (fun i h => (e _ h).trans (t _ h).2.1.symm) m a v

end NR15.Hull

end

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Hull
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u v r z x y : ℕ} [NeZero n]
  {i j : Fin n} {V : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {m : Mem Bool} {Z : List (Fin n)} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}
local notation "Γ" => orderTag n κ
local notation "zone" => Old.area n κ
local notation "tip" => Old.pin n κ
local notation "fin" => Runs.tip D
local notation "stamp" => level n κ
local notation "markedAt" => Reel.flagged κ μ
local notation "wt" => lengthAt (Γ)
local notation "costOf" => beginAt (Γ)
local notation "price0" => localAt (Γ) P

namespace Given
variable (h : Given n d N H Q κ D p₀ μ m)
include h


theorem blocks : Runs.Blocks κ.1 (point κ) D := h.sound.blocks

theorem ordered : Orderly n κ := by
  obtain ⟨_,_,_,_,_,_,_,e,c,_⟩ := h.witness
  exact Reel.orderly e.taped c

theorem proper (b₀ : k < κ.1) : Proper n d κ k := by
  obtain ⟨_,_,_,_,_,_,_,e,c,f,_⟩ := h.witness
  exact from_taped e.taped (Nat.zero_le k) (by rwa [zero_add,← c]) f

theorem axis (b₀ : k < κ.1) : point κ k = (tip k).val := (h.proper b₀).addr

theorem nested (a₀ : k ≤ l) (b₀ : l < κ.1) (u₀ : i ∈ zone k)
    (w₀ : i ∈ zone l) : zone k ⊆ zone l := by
  rcases a₀.eq_or_lt with rfl|u
  · exact subset_rfl
  exact (h.ordered.monotone k l u b₀).resolve_right
    fun r => Set.disjoint_left.mp r w₀ u₀

theorem constant (a₀ : t < D.1) (s : cut D t ≤ k) (e : k < cut D (t+1)) :
    tip k = tip (fin t) := by
  have u := h.blocks.same _ a₀ k s e
  rw [h.axis (e.trans_le (h.blocks.upper a₀)),h.axis (h.blocks.room a₀)] at u
  exact Fin.ext u

theorem stable (a₀ : t < D.1) (s : cut D t ≤ k) (u : k ≤ l) (e : l < cut D (t+1)) :
    tip k = tip l :=
  (h.constant a₀ s (u.trans_lt e)).trans (h.constant a₀ (s.trans u) e).symm

theorem inclusion (a₀ : t < D.1) (s : cut D t ≤ k) (u : k ≤ l) (e : l < cut D (t+1)) :
    zone k ⊆ zone l := by
  have b := e.trans_le (h.blocks.upper a₀)
  have v := (h.proper (u.trans_lt b)).pivot
  rw [h.stable a₀ s u e] at v
  exact h.nested u b v (h.proper b).pivot

omit h in
theorem price (u : Kept (Γ).Known true 0 α π P σ T E) (v : κ.1 = α.nodes)
    (a₀ : k < κ.1) : costOf k = price0 k (tip k) ∧ 0 < wt k := by
  have a : (Γ).count = α.nodes := v
  exact pin_time u (Ends.all a) (by omega) (Nat.zero_le k) (by omega)

theorem span_pos (a₀ : k < κ.1) : 0 < wt k := by
  obtain ⟨_,_,_,_,_,_,_,e,c,_⟩ := h.witness
  exact (price e c a₀).2

theorem next_fee (e : k+1 < κ.1) (a : tip k = tip (k+1)) :
    costOf (k+1) = costOf k + wt k := by
  obtain ⟨_,_,_,_,_,_,_,u,v,_⟩ := h.witness
  have b : k < κ.1 := Nat.lt_of_succ_lt e
  have z : (Γ).zone k (tip k) := (h.proper b).pivot
  have w : ((Γ).flags k).1 = ((Γ).axes (tip k)).val := h.axis b
  rw [(price u v e).1,(price u v b).1,← a,local_step (show k < (Γ).count from b) z,
    ite_eq_left w]
  omega

theorem mentioned (k : ℕ) : Spur.mentioned n κ m k = true ↔ Reel.flagged κ μ k := by
  rw [Spur.mentioned,decide_eq_true_eq]
  have f := enumerate_spec (fun i => m i && places κ k i) n
  constructor
  · intro w
    obtain ⟨a,g⟩ := f.valid 0 w
    obtain ⟨u,w⟩ := Bool.and_eq_true _ _ |>.mp g
    exact ⟨⟨_,a⟩,w,(h.bits _).mp u⟩
  rintro ⟨i,b,a⟩
  have c : m i.val && places κ k i.val := Bool.and_eq_true _ _ |>.mpr ⟨(h.bits _).mpr a,b⟩
  obtain ⟨j,l,_⟩ := f.all _ i.isLt c
  exact Nat.zero_lt_of_lt l

end Given
end NR15.Hull

end

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Hull
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u v r z x y : ℕ} [NeZero n]
  {i j : Fin n} {V : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {m : Mem Bool} {Z : List (Fin n)} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}
local notation "Γ" => orderTag n κ
local notation "zone" => Old.area n κ
local notation "tip" => Old.pin n κ
local notation "fin" => Runs.tip D
local notation "stamp" => level n κ
local notation "markedAt" => Reel.flagged κ μ
local notation "wt" => lengthAt (Γ)
local notation "costOf" => beginAt (Γ)
local notation "price0" => localAt (Γ) P


def ask (n : ℕ) (κ : Replace.Packet F) (D : Postorder.Split.Table)
    (m : Mem Bool) (q t k : ℕ) :=
  decide (cut D (t+1) ≤ k) ||
    (decide (cut D t ≤ k) && Spur.mentioned n κ m k && decide (q ≤ level n κ k))

def boundary (n : ℕ) (κ : Replace.Packet F) (D : Postorder.Split.Table)
    (m : Mem Bool) (q t : ℕ) :=
  Bisect.boundary (ask n κ D m q t) κ.1

def Active (n : ℕ) (κ : Replace.Packet F) (D : Postorder.Split.Table)
    (m : Mem Bool) (q t : ℕ) :=
  decide (boundary n κ D m q t < boundary n κ D m (q+1) t)

def sources (n : ℕ) (κ : Replace.Packet F) (D : Postorder.Split.Table)
    (m : Mem Bool) (q : ℕ) := enumerate (Active n κ D m q) D.1

local notation "A₀" => ask n κ D m
local notation "B₀" => boundary n κ D m
local notation "I₀" => sources n κ D m

namespace Given
variable (h : Given n d N H Q κ D p₀ μ m)
include h

omit h in
theorem ask_end (a : cut D (t+1) ≤ k) : A₀ q t k = true := by
  simp [ask,a]

theorem ask_eq (e : k < cut D (t+1)) :
    A₀ q t k = true ↔ cut D t ≤ k ∧ markedAt k ∧ q ≤ stamp k := by
  simp only [ask,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,h.mentioned]
  exact ⟨fun y => let g := y.resolve_left e.not_ge; ⟨g.1.1,g.1.2,g.2⟩,
    fun ⟨x,y,z⟩ => .inr ⟨⟨x,y⟩,z⟩⟩

theorem ask_mono (a : t < D.1) (u : k ≤ l) (e : A₀ q t k = true) :
    A₀ q t l = true := by
  rcases le_or_gt (cut D (t+1)) l with f|f
  · exact ask_end f
  obtain ⟨r,⟨i,s,g⟩,v⟩ := (h.ask_eq (u.trans_lt f)).mp e
  have z := h.inclusion a r u f
  exact (h.ask_eq f).mpr ⟨r.trans u,⟨i,z s,g⟩,v.trans (level_mono z)⟩

theorem ask_boundary (a : t < D.1) (q : ℕ) (k : ℕ) :
    B₀ q t ≤ k ↔ A₀ q t k = true := by
  have b : A₀ q t κ.1 = true := ask_end (h.blocks.upper a)
  obtain ⟨_,u,w⟩ := Bisect.spec b
  refine ⟨fun c => h.ask_mono a c u,?_⟩
  intro v
  by_contra! e
  have r := w (Nat.zero_lt_of_lt e)
  have g := h.ask_mono a (Nat.le_sub_one_of_lt e) v
  exact Bool.false_ne_true (r.symm.trans g)

theorem upper (a : t < D.1) (q : ℕ) : B₀ q t ≤ cut D (t+1) :=
  (h.ask_boundary a _ _).mpr (ask_end le_rfl)

theorem lower (a : t < D.1) (q : ℕ) : cut D t ≤ B₀ q t := by
  have p := (h.ask_boundary a q _).mp le_rfl
  rcases (h.upper a q).eq_or_lt with b|b
  · exact (h.blocks.step t a).le.trans_eq b.symm
  exact ((h.ask_eq b).mp p).1

theorem between (a : t < D.1) (q : ℕ) (k : ℕ) :
    B₀ q t ≤ k ∧ k < B₀ (q+1) t ↔
      cut D t ≤ k ∧ k < cut D (t+1) ∧ markedAt k ∧ stamp k = q := by
  constructor
  · rintro ⟨u,v⟩
    have b := v.trans_le (h.upper a _)
    obtain ⟨c,i,z⟩ := (h.ask_eq b).mp ((h.ask_boundary a _ _).mp u)
    refine ⟨c,b,i,le_antisymm ?_ z⟩
    exact le_of_not_gt fun g => v.not_ge ((h.ask_boundary a _ _).mpr ((h.ask_eq b).mpr ⟨c,i,g⟩))
  rintro ⟨c,b,i,z⟩
  refine ⟨(h.ask_boundary a _ _).mpr ((h.ask_eq b).mpr ⟨c,i,z.ge⟩),?_⟩
  exact lt_of_not_ge fun g => (by
    have p := ((h.ask_eq b).mp ((h.ask_boundary a _ _).mp g)).2.2
    omega)

end Given
end NR15.Hull

end

