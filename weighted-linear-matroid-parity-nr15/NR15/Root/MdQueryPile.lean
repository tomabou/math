import NR15.Root.MdSlice
import NR15.Root.MdDrift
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
  {n d N H Q b c k l a t q s u v r z x y : ℕ} [NeZero n]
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

/-- A packed cumulative column. There is room for one exceptional increment
per interval and one sentinel. -/
def cell (x : ℤ × F) : FrameAt F :=
  (0,0,0,((0,0),fun _ => 0,(fun _ _ => 0),fun _ => 0),x.1.toNat,0,x.2)

def encode (d : ℕ) (x : Mem (ℤ × F)) : Pile F :=
  (0,d+1,tab (cell (0,0)) (d+1) fun k => cell (x k))

def prev (x : Mem (ℤ × F)) (k : ℕ) : ℤ × F :=
  if k = 0 then (0,0) else x (k-1)

theorem observe {x : Mem (ℤ × F)} (r : k ≤ d+1) :
    let p := Pile.sliceAt (encode d x) (d+1-k)
    (Pile.total p,Pile.factor p) = ((prev x k).1.toNat,(prev x k).2) := by
  have len (q : ℕ) : (Pile.sliceAt (encode d x) q).1 = 0 := by
    rw [Pile.sliceAt]
    split
    · rfl
    change (tab (cell ((0,0):ℤ × F)) (d+1) (fun k => cell (x k)) (d+1-q)).1 = 0
    simp only [tab]
    split <;> rfl
  have v : (Pile.sliceAt (encode d x) (d+1-k)).2.1 = k := by
    rw [Pile.slice_height]
    change d+1-(d+1-k) = k
    omega
  have same (q : ℕ) : (Pile.sliceAt (encode d x) q).2.2 = (encode d x).2.2 := by
    rw [Pile.sliceAt]
    split <;> rfl
  dsimp only
  simp only [Pile.total,Pile.factor,len,Nat.zero_add,v,Pile.prefixAt,same,prev]
  by_cases y : k = 0
  · rw [ite_eq_left y,ite_eq_left y]
    rfl
  simp only [ite_eq_right y]
  change ((tab (cell (0,0)) (d+1) (fun k => cell (x k)) (k-1)).2.2.2.2.1,
    (tab (cell (0,0)) (d+1) (fun k => cell (x k)) (k-1)).2.2.2.2.2.2) = _
  rw [tab_in _ _ (show k-1 < d+1 from by omega)]
  rfl

theorem coded {x : Mem (ℤ × F)} (r : k ≤ d+1)
    (a : 0 ≤ (prev x k).1) (u : 0 ≤ (prev x (d+1)).1) :
    let p := encode d x
    age p (d+1-k) = (prev x (d+1)).1 - (prev x k).1 ∧
      Pile.factor (Pile.sliceAt p (d+1-k)) = (prev x k).2 := by
  have v := observe (x:=x) r
  have w := observe (x:=x) (le_refl (d+1))
  rw [Nat.sub_self,Pile.slice_zero] at w
  dsimp only at v w ⊢
  simp only [age,(Prod.mk.inj v).1,(Prod.mk.inj w).1,Int.toNat_of_nonneg a,
    Int.toNat_of_nonneg u,(Prod.mk.inj v).2,and_self]

/-- Lookup at any cumulative time, including coincident zero increments. -/
theorem decode {x : Mem (ℤ × F)} {v : ℤ} {b : F}
    (s : ∀ k ≤ d+1, 0 ≤ (prev x k).1)
    (m : ∀ k ≤ d+1, (prev x k).1 ≤ v →
      (k < d+1 → v < (prev x (k+1)).1) → (prev x k).2 = b)
    (p : 0 ≤ v) (q : v ≤ (prev x (d+1)).1) :
    probe (encode d x) ((prev x (d+1)).1 - v) = (prev x (d+1)).2 - b := by
  let u := encode d x
  let a := (prev x (d+1)).1-v
  let t := index u a
  have h : mark u a (d+1) = true := by
    rw [Balance.mark,ite_eq_right]
    change ¬decide (d+1 < d+1) = true
    simp
  obtain ⟨l,r,f⟩ : t ≤ d+1 ∧ mark u a t = true ∧ (0 < t → mark u a (t-1) = false) :=
    Bisect.spec h
  let k := d+1-t
  have k₀ : k ≤ d+1 := Nat.sub_le _ _
  have k₁ : d+1-k = t := by unfold k;omega
  have w := coded k₀ (s _ k₀) (s _ le_rfl)
  dsimp only at w
  rw [k₁] at w
  have g : (prev x k).1 ≤ v := by
    by_cases r₁ : t < d+1
    · change mark (encode d x) a t = true at r
      rw [Balance.mark,ite_eq_left (decide_eq_true (show t < (encode d x).2.1 from r₁)),
        decide_eq_true_eq,w.1] at r
      unfold a at r
      omega
    rw [show k = 0 by unfold k;omega]
    exact p
  have y : k < d+1 → v < (prev x (k+1)).1 := by
    intro v₀
    have n : 0 < t := by unfold k at v₀;omega
    have z := f n
    have r₀ := coded v₀ (s _ v₀) (s _ le_rfl)
    dsimp only at r₀
    rw [show d+1-(k+1) = t-1 by omega] at r₀
    change mark (encode d x) a (t-1) = false at z
    rw [Balance.mark,ite_eq_left (decide_eq_true (show t-1 < (encode d x).2.1 from
      (show t-1 < d+1 by omega))),decide_eq_false_iff_not,r₀.1] at z
    unfold a at z
    have y' : v < (prev x k.succ).1 := by omega
    exact y'
  have w₀ := (coded (le_refl (d+1)) (s _ le_rfl) (s _ le_rfl)).2
  rw [Nat.sub_self,Pile.slice_zero] at w₀
  change Pile.factor (encode d x) - Pile.factor (Pile.sliceAt (encode d x) t) = _
  rw [w₀,w.2,m k k₀ g y]

def jump (κ : Replace.Packet F) (o i : ℕ) : F :=
  if (κ.2.1.2 o).1 = i then 0 else κ.2.2 o i

variable {χ : Fin n → Bool}
local notation "tag" => orderTag n κ

theorem step_jump {x : Slip F (Fin n)} (a : Has (tag) o x)
    (h : ProperAt n χ κ o) (i : Fin n) : Balance.delta x i = jump κ o i.val := by
  have pin : (κ.2.1.2 o).1 = x.center.val := a.pin
  have t : x.center = Old.pin n κ o := Fin.ext (pin.symm.trans h.addr)
  have y : (tag).col o i = κ.2.2 o i.val :=
    rectangle_in κ.2.2 a.valid i.isLt
  have z : x.values i = κ.2.2 o i.val := (congrFun a.row i).symm.trans y
  simp only [Balance.delta,jump,z,pin,Fin.val_inj]
  by_cases u : i = x.center
  · rw [u,t,ite_eq_left rfl,ite_eq_left rfl]
    have m := h.diag
    rw [Old.delta,Wedge.offset,show (tag).col o (Old.pin n κ o) = κ.2.2 o (Old.pin n κ o).val
      from rectangle_in κ.2.2 a.valid (Old.pin n κ o).isLt] at m
    simpa [Skew.axis] using m
  rw [ite_eq_right u,ite_eq_right (Ne.symm u),sub_zero]

theorem fits {xs : List (Slip F (Fin n))} {p : Pile F} (i : Fin n)
    (v : Raw n χ κ D p₀) (x : Read (tag) 0 xs)
    (m : ∀ o < κ.1, probe p (suffix κ i.val o) - probe p (suffix κ i.val (o+1)) = jump κ o i.val) :
    Fits i (probe p) (suffix κ i.val xs.length) xs := by
  induction xs with
  | nil => trivial
  | cons a xs ih =>
    rw [Read,Nat.zero_add] at x
    have q : suffix κ i.val xs.length = suffix κ i.val (xs.length+1) + spent i a := by
      rw [suffix_succ,spent]
      change _ + (if (tag).zone xs.length i then ((tag).flags xs.length).2.2.2.1 else 0) = _
      simp only [x.1.area,x.1.time]
    rw [Balance.Fits,List.length_cons,← q]
    refine ⟨?_,ih x.2⟩
    intro y
    have w := step_jump x.1 (v.proper x.1.valid) i
    rw [w,← m _ x.1.valid,q,spent,ite_eq_left y]

end NR15.Root.Needles
