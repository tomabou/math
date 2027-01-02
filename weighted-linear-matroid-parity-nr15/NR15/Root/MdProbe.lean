import NR15.Root.MdInterval
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Needles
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
namespace Sheet
variable (z : Sheet F) (i : ℕ)

theorem saved (h : k < l) : z.walk i l k = z.walk i (k+1) k := by
  induction l,h using Nat.le_induction with
  | base => rfl
  | succ l h ih =>
    rw [walk,scan,store_other _ _ (by omega)]
    exact ih

theorem upto (l : ℕ) : (prev (z.walk i l) l).2 = ∑ k ∈ range l, z.payment i k := by
  induction l with
  | zero => simp [prev]
  | succ l ih =>
    rw [prev,ite_eq_right (Nat.succ_ne_zero _),Nat.add_sub_cancel,walk,scan,store_same,
      sum_range_succ,← ih]
    split <;> simp_all [prev,walk]

theorem upto_at (h : k ≤ z.bands.1) :
    (prev (z.track i) k).2 = ∑ j ∈ range k, z.payment i j := by
  rw [← z.upto i k]
  rcases Nat.eq_zero_or_pos k with e|e
  · rw [e];rfl
  rw [prev,prev,ite_eq_right (by omega : k ≠ 0),ite_eq_right (by omega : k ≠ 0),
    track,store_other _ _ (by omega),z.saved i (show k-1 < z.bands.1 by omega),
    Nat.sub_add_cancel e]

theorem terminal : prev (z.track i) (z.bands.1+1) =
    (z.ages i 0, ∑ j ∈ range z.bands.1, z.payment i j) := by
  rw [prev,ite_eq_right (Nat.succ_ne_zero _),Nat.add_sub_cancel,track,store_same,← z.upto i]
  split <;> simp_all [prev]

theorem clock_at (h : k < z.bands.1) : (prev (z.track i) (k+1)).1 = z.date i k := by
  rw [prev,ite_eq_right (Nat.succ_ne_zero _),Nat.add_sub_cancel,track,store_other _ _ (by omega),
    z.saved i h,walk,scan,store_same]

end Sheet

variable {χ : Fin n → Bool}
local notation "data" => decorate n κ D p₀
local notation "loc" => Sheet.place (data)
local notation "record" => Sheet.track (data)
local notation "amount" => Sheet.payment (data)
local notation "whenAt" => ageAt κ (Fin.val i)

def called (z : Sheet F) (i o : ℕ) :=
  ∑ k ∈ range z.bands.1, if z.place i k < o then z.payment i k else 0

namespace Bound
variable (v : Bound n χ κ D p₀)
include v

theorem selected (u : t < D.1) (w : k < D.1) (r : k < t) :
    loc i.val k < loc i.val t :=
  (v.place_in (i:=i) w).2.trans_le ((v.blocks.mono r u.le).trans (v.place_in u).1)

theorem payoff (u : o < κ.1) :
    called (data) i.val (o+1) = called (data) i.val o + jump κ o i.val := by
  obtain ⟨k,w,a,b⟩ := v.blocks.inside u
  have e : called (data) i.val (o+1) - called (data) i.val o = jump κ o i.val := by
    rw [called,called,← sum_sub_distrib,show (data).bands.1 = D.1 by rfl,sum_eq_single_of_mem k (mem_range.mpr w)]
    · have e : amount i.val k = jump κ (loc i.val k) i.val := rfl
      by_cases f : loc i.val k = o
      · rw [e,f];simp
      have g := not_ne_iff.mp (mt (v.place_eq w a b) f)
      rw [g]
      split <;> split <;> first | omega | simp
    · intro t h z
      change t ∈ range D.1 at h
      have q := mem_range.mp h
      have g : loc i.val t ≠ o := by
        rcases lt_or_gt_of_ne z with x|x
        · exact ne_of_lt ((v.place_in (i:=i) q).2.trans_le ((v.blocks.mono x w.le).trans a))
        exact ne_of_gt (b.trans_le ((v.blocks.mono x q.le).trans (v.place_in (i:=i) q).1))
      split <;> split <;> first | omega | simp
  exact (sub_eq_iff_eq_add.mp e).trans (add_comm _ _)

theorem times (h : k ≤ D.1+1) : 0 ≤ (prev (record i.val) k).1 := by
  have z : whenAt 0 = 0 := by simp [ageAt]
  rw [← z]
  rcases h.eq_or_lt with rfl|g
  · erw [Sheet.terminal]
    change _ ≤ (data).ages i.val 0
    rw [v.at_start i]
    exact v.growing (Nat.zero_le _) le_rfl
  cases k with
  | zero => exact z.le
  | succ k =>
    have f : k < D.1 := Nat.lt_of_succ_lt_succ g
    have m := (v.place_in (i:=i) f).2.trans_le (v.blocks.upper f)
    rw [Sheet.clock_at _ _ f,v.date_eq i f]
    exact v.growing (Nat.zero_le _) m

theorem recorded (w : o ≤ κ.1)
    (k) (u : k ≤ D.1+1) (a : (prev (record i.val) k).1 ≤ (whenAt) o)
    (b : k < D.1+1 → whenAt o < (prev (record i.val) (k+1)).1) :
    (prev (record i.val) k).2 = called (data) i.val o := by
  have y : (prev (record i.val) k).2 = ∑ j ∈ range (min k D.1), amount i.val j := by
    by_cases f : k ≤ D.1
    · rw [min_eq_left f];exact Sheet.upto_at _ _ f
    rw [show k = D.1+1 by omega,min_eq_right (by omega)]
    exact congrArg Prod.snd (Sheet.terminal (data) i.val)
  rw [y,called]
  have a₀ (j) (h : j < D.1) (e : j < k) :
      whenAt (loc i.val j+1) ≤ whenAt o := by
    refine le_trans ?_ a
    rcases u.eq_or_lt with rfl|g
    · erw [Sheet.terminal]
      change _ ≤ (data).ages i.val 0
      rw [v.at_start i]
      exact v.growing ((v.place_in (i:=i) h).2.trans_le (v.blocks.upper h)) le_rfl
    cases k with
    | zero => omega
    | succ k =>
      have f : k < D.1 := Nat.lt_of_succ_lt_succ g
      rw [Sheet.clock_at _ _ f,v.date_eq i f]
      refine v.growing ?_ ((v.place_in (i:=i) f).2.trans_le (v.blocks.upper f))
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ e) with z|rfl
      · exact Nat.add_le_add_right (v.selected f h z).le _
      exact le_rfl
  have a₁ (j) (h : j < D.1) (e : k ≤ j) : ¬ loc i.val j < o := by
    intro z
    have f := e.trans_lt h
    have r := b (by omega)
    rw [Sheet.clock_at _ _ f,v.date_eq i f] at r
    refine r.not_ge (v.growing ?_ w)
    rcases e.eq_or_lt with rfl|a
    · exact z
    exact (v.selected (i:=i) h f a).trans z
  calc
    _ = ∑ j ∈ range (min k D.1), if loc i.val j < o then amount i.val j else 0 := by
      refine sum_congr rfl ?_
      intro j s
      obtain ⟨e,h⟩ := lt_min_iff.mp (mem_range.mp s)
      by_cases r : loc i.val j < o
      · rw [ite_eq_left r]
      rw [ite_eq_right r]
      apply not_ne_iff.mp
      intro u
      have z := (v.place_in (i:=i) h).2.trans_le (v.blocks.upper h)
      exact (v.changing (i:=i) z u).not_ge
        ((a₀ j h e).trans (v.growing (le_of_not_gt r) z.le))
    _ = ∑ j ∈ range D.1, if loc i.val j < o then amount i.val j else 0 := by
      apply sum_subset (range_mono (min_le_right _ _))
      intro j h m
      have l := mem_range.mp h
      have f : k ≤ j := by have z := mt mem_range.mpr m;omega
      rw [ite_eq_right (a₁ j l f)]


theorem lookup (w : o ≤ κ.1) :
    probe ((data).columns i.val) (suffix κ i.val o) =
      (prev (record i.val) (D.1+1)).2 - called (data) i.val o := by
  have p : 0 ≤ whenAt o := (show whenAt 0 = 0 by simp [ageAt]) ▸
    v.growing (i:=i) (Nat.zero_le _) w
  have z : (prev (record i.val) (D.1+1)).1 = ageAt κ i.val κ.1 := by
    erw [Sheet.terminal];exact v.at_start i
  have q := (v.growing (i:=i) w le_rfl).trans_eq z.symm
  rw [Sheet.columns,tab_in _ _ (show i.val < (data).width from i.isLt),suffix,← z]
  exact decode (fun _ h => v.times h) (v.recorded w) p q

theorem used (w : Bands.Compact n m κ) :
    Balance.Uses n κ (data).columns := by
  obtain ⟨_,xs,d,_⟩ := w
  refine ⟨xs,d,fun i => ?_⟩
  have h := fits (p:=(data).columns i.val) i v.toRaw d.2 (by
    intro o a
    rw [v.lookup a.le,v.lookup a,v.payoff a]
    ring)
  rwa [← d.1,suffix_end] at h

theorem bounded : Pages.Compressed.Bounded (data).columns n (D.1+1) := by
  intro i h
  rw [Sheet.columns,tab_in _ _ (show i < (data).width from h)]
  exact le_rfl

end Bound

end NR15.Root.Needles
