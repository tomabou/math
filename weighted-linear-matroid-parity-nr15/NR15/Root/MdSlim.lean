import NR15.Root.MdNearby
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
theorem increasing (m : Mem Bool) (h : k ≤ l) : idx m k ≤ idx m l := by
  induction l,h using Nat.le_induction with
  | base => rfl
  | succ l _ g =>
    rcases eq_or_ne (m l) true with a|a
    · rw [rank_yes m l a]
      exact g.trans (Nat.le_succ _)
    rwa [rank_no m l a]

def walk (m : Mem Bool) (q : ℕ) :=
  scan (fun _ => (0:ℕ)) (fun k v => store v (k+1) (v k + if m k then 1 else 0)) q

theorem walk_done (m : Mem Bool) (h : k ≤ l) : walk m l k = idx m k := by
  induction l generalizing k with
  | zero =>
    obtain rfl : k = 0 := by omega
    rfl
  | succ l ih =>
    have e : walk m (l+1) = store (walk m l) (l+1)
        (walk m l l + if m l then 1 else 0) := rfl
    rcases h.eq_or_lt with rfl|a
    · rw [e,store_same,ih le_rfl]
      rcases eq_or_ne (m l) true with y|y
      · rw [rank_yes m l y,ite_eq_left y]
      rw [rank_no m l y,ite_eq_right y,Nat.add_zero]
    rw [e,store_other _ _ a.ne]
    exact ih (Nat.le_of_lt_succ a)

theorem listed (m : Mem Bool) (h : k < idx m l) :
    (enumerate m l).2 k < l ∧ m ((enumerate m l).2 k) = true ∧
    idx m ((enumerate m l).2 k) = k := by
  obtain ⟨u,w⟩ := (enumerate_spec m l).valid k h
  exact ⟨u,w,(enumerate_spec m l).inject _ (saved_at u w).1 _ h (saved_at u w).2⟩

theorem plotted {m : Mem Bool} {A B : ℕ} (_s : A ≤ B) (u : B ≤ l)
    (v : idx m A ≤ k) (e : k < idx m B) :
    let i := (enumerate m l).2 k
    A ≤ i ∧ i < B ∧ m i = true ∧ idx m i = k := by
  obtain ⟨_,w,h⟩ := listed m (e.trans_le (increasing _ u))
  refine ⟨le_of_not_gt ?_,lt_of_not_ge ?_,w,h⟩
  · intro a
    exact ((saved_at a w).1.trans_le v).ne h
  intro a
  exact (e.trans_le (increasing _ a)).ne h.symm

abbrev Guide := (ℕ × ℕ) × Postorder.Split.Table × Mem ℕ
abbrev Data := Guide × Mem Bool

def shelf (n : ℕ) (κ : Replace.Packet F) (D : Postorder.Split.Table)
    (p₀ : Mem ℕ) (m : Mem Bool) : Data := (((n,κ.1),D,p₀),m)

namespace Data
variable (x : Data)
abbrev width := x.1.1.1
abbrev count := x.1.1.2
abbrev cuts := x.1.2.1
abbrev pos := x.1.2.2
abbrev keep := x.2

def indexed := walk x.keep x.count
def jumps (v : Mem ℕ) (D : Postorder.Split.Table) :=
  tab false D.1 fun k => decide (v (pt D k) < v (pt D (k+1)))
def nonempty := jumps x.indexed x.cuts
def names := enumerate x.nonempty x.cuts.1
def table (v : Mem ℕ) (D : Postorder.Split.Table) (r : Ids) :=
  (r.1,tab (0,0) (r.1+1) fun k =>
    (0, if k = 0 then 0 else v (pt D (r.2 (k-1)+1))))
def thin := table x.indexed x.cuts x.names
def index (v : Mem ℕ) (r : Ids) (n : ℕ) (p₀ : Mem ℕ) :=
  Flat.image 0 r.1 n fun k i => v (p₀ (r.2 k*n+i))
def positions := index x.indexed x.names x.width x.pos
abbrev out := (x.thin,x.positions)
end Data

variable {x : Data}
structure Good (x : Data) : Prop where
  zero : pt x.cuts 0 = 0
  last : pt x.cuts x.cuts.1 = x.count
  mono : ∀ {a b}, a ≤ b → b ≤ x.cuts.1 → pt x.cuts a ≤ pt x.cuts b

namespace Good
variable (h : Good x)
include h

theorem upper (u : k ≤ x.cuts.1) : pt x.cuts k ≤ x.count :=
  (h.mono u le_rfl).trans_eq h.last

theorem jump (u : k < x.cuts.1) :
    x.nonempty k = true ↔ idx x.keep (pt x.cuts k) < idx x.keep (pt x.cuts (k+1)) := by
  rw [Data.nonempty,Data.jumps,tab_in _ _ u,decide_eq_true_eq,Data.indexed,
    walk_done _ (h.upper u.le),walk_done _ (h.upper u)]

theorem next (a : k < x.cuts.1) (b : x.nonempty k = true) :
    pt x.thin (idx x.nonempty k + 1) = idx x.keep (pt x.cuts (k+1)) := by
  obtain ⟨v,y⟩ := saved_at a b
  let i := idx x.nonempty k
  have e : i+1 < x.names.1+1 := Nat.succ_lt_succ v
  change (x.thin.2 (i+1)).2 = _
  simp only [Data.thin,Data.table,tab_in _ _ e]
  simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
  have w : x.names.2 i = k := y
  rw [w,Data.indexed,walk_done _ (h.upper a)]

theorem record (u : k ≤ x.cuts.1) :
    pt x.thin (idx x.nonempty k) = idx x.keep (pt x.cuts k) := by
  induction k with
  | zero =>
    rw [h.zero]
    change (x.thin.2 0).2 = 0
    simp only [Data.thin,Data.table,tab_in _ _ (Nat.zero_lt_succ _)]
    simp
  | succ k ih =>
    rcases eq_or_ne (x.nonempty k) true with b|b
    · rw [rank_yes _ _ b];exact h.next u b
    rw [rank_no _ _ b,ih (Nat.le_of_succ_le u)]
    exact le_antisymm (increasing _ (h.mono (Nat.le_succ _) u))
      (le_of_not_gt (mt (h.jump u).mpr b))

theorem pair (u : k < x.thin.1) :
    x.names.2 k < x.cuts.1 ∧
    pt x.thin k = idx x.keep (pt x.cuts (x.names.2 k)) ∧
    pt x.thin (k+1) = idx x.keep (pt x.cuts (x.names.2 k+1)) ∧
    pt x.thin k < pt x.thin (k+1) := by
  obtain ⟨a,b,e⟩ := listed x.nonempty (l:=x.cuts.1) u
  change x.names.2 k < _ at a
  change x.nonempty (x.names.2 k) = true at b
  change idx x.nonempty (x.names.2 k) = k at e
  have m := h.record a.le
  have d := h.next a b
  rw [e] at m d
  exact ⟨a,m,d,(m.trans_lt ((h.jump a).mp b)).trans_eq d.symm⟩

theorem indices (u : k < x.thin.1) (t : pt x.thin k ≤ l) (r : l < pt x.thin (k+1)) :
    let i := (enumerate x.keep x.count).2 l
    pt x.cuts (x.names.2 k) ≤ i ∧ i < pt x.cuts (x.names.2 k+1) ∧
      x.keep i = true ∧ idx x.keep i = l := by
  obtain ⟨a,b,c,_⟩ := h.pair u
  rw [b] at t
  rw [c] at r
  exact plotted (h.mono (Nat.le_succ _) a) (h.upper a) t r

end Good

end NR15.Root.Tidy
