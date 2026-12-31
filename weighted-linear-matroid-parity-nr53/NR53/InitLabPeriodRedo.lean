import NR53.InitLabPeriodRecount
import NR53.InitLabPeriodLists
import NR53.Cabinet

/-! The materialized stack above a virtual leaf uses only scalar reads and writes, including its auxiliary sums. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Finset Front Phys Skew Skew.Hubs Wedge
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n D d e u r m N t k a b l : ℕ} {x y : Cabinet F} {h g z : Pile F}
  {i j : Fin n}

section
open Tables

def rebuilt (a : Tables) (x : Cabinet F) (i : ℕ) :=
  if inVirtual a i then reroot i (a.owners i) (a.depths i) (x.2 i) else x.2 i

def branchesAt (n : ℕ) (a : Tables) (x : Cabinet F) :=
  tab (blankPile F) n (rebuilt a x)

def trimmed (n : ℕ) (a : Tables) (x : Cabinet F) : Cabinet F :=
  (x.1,branchesAt n a x)

theorem fixed_restore {i d : X → ℕ} {h g : X → Pile F}
    (q : Fixed F i) (z : Fixed F h) (b : Fixed F d) (y : Fixed F g) :
    Fixed F (fun w => restoreLevel (i w) (h w) (d w) (g w)) := by
  have a := z.snd.snd.get (z.snd.fst.dec (b.inc (.num 1)))
  have p := a.snd.fst
  have v := a.snd.snd.fst
  have f := y.fst.pair (p.pair (v.pair (a.snd.snd.snd.fst.pair (accumulate_cost y q p v))))
  exact (fixed_length z b).pair ((y.snd.fst.inc (.num 1)).pair (y.snd.snd.put y.snd.fst f))

abbrev RebuildInput (F : Type) := Tables × Cabinet F

theorem pay_rebuilt (x : I → RebuildInput F × ℕ) (b : Budget T)
    (l : ∀ i, ((x i).1.1.depths (x i).2:ℝ) ≤ T i) :
    Paid F x (fun i => rebuilt (x i).1.1 (x i).1.2 (x i).2) T := by
  have a := Fixed.var (F:=F) (X:=RebuildInput F × ℕ)
  have v := Fixed.var (F:=F) (X:=((RebuildInput F × ℕ) × ℕ) × Pile F)
  have h := a.fst.fst
  have o := h.snd.fst.get a.snd
  have z := a.fst.snd.snd.get a.snd
  have d := h.fst.get a.snd
  have y := v.fst.fst
  have f := fixed_restore y.snd (y.fst.snd.snd.get y.snd)
    ((y.fst.fst.fst.get y.snd).dec (v.fst.snd.inc (.num 1))) v.snd
  have r := d.payScan (fixed_virtual (i:=Prod.snd) o (fixed_length z d)) f x b l
  have test : Fixed F (fun x : RebuildInput F × ℕ => inVirtual x.1.1 x.2) :=
    h.snd.snd.snd.snd.snd.snd.snd.fst.get o
  apply Paid.split b (test.paid x b)
  · exact (r.pull Subtype.val).congr (fun i => (ite_eq_left i.property).symm)
  · exact ((z.paid x b).pull Subtype.val).congr (fun i => (ite_eq_right i.property).symm)

end

/-! Rebuild the active prefix on top of an externally priced virtual root. -/
section
open Matrix
variable {mask : Mem Bool} {ρ len : Mem ℕ}
open scoped Classical
namespace Bound

def seedPath (i b t d : ℕ) (h : Pile F) :=
  scan (virtualPile F i b t) (fun k => restoreLevel i h (d-(k+1))) d

theorem seedPath_zero (i b t : ℕ) (h : Pile F) :
    seedPath i b t 0 h = virtualPile F i b t := rfl

theorem seedPath_succ (i b t d : ℕ) (h : Pile F) :
    seedPath i b t (d+1) h =
      Pile.add (seedPath i b t d (Pile.pop h)) h.1 (Pile.top h).2.1
        (Pile.top h).2.2.1 (Pile.top h).2.2.2 i := by
  have main (k : ℕ) (a : k ≤ d) :
      scan (virtualPile F i b t)
          (fun t => restoreLevel i h (d+1-(t+1))) k =
      scan (virtualPile F i b t)
          (fun t => restoreLevel i (Pile.pop h) (d-(t+1))) k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [scan,scan,ih (by omega),restore_pop,
        show d+1-(k+1) = d-(k+1)+1 by omega]
  unfold seedPath
  rw [scan,main d le_rfl,Nat.sub_self]
  rfl

theorem seedPath_height (i b t d : ℕ) (h : Pile F) :
    (seedPath i b t d h).2.1 = d+1 := by
  induction d generalizing h with
  | zero => rfl
  | succ d ih =>
    rw [seedPath_succ]
    exact congrArg Nat.succ (ih (Pile.pop h))

theorem seedPath_sums (i b t d : ℕ) (h : Pile F) :
    Pile.Sums i (seedPath i b t d h) := by
  induction d generalizing h with
  | zero => exact virtual_sums _ _ _
  | succ d ih =>
    rw [seedPath_succ]
    exact (ih (Pile.pop h)).add _ _ _ _

theorem seedPath_depth (i b t : ℕ) (q : TrueDepth h) (positive : 0 < t) (a : d ≤ h.2.1) :
    TrueDepth (seedPath i b t d h) := by
  induction d generalizing h with
  | zero => exact virtual_depth _ _ positive
  | succ d ih =>
    rw [seedPath_succ]
    have z : 0 < h.2.1 := by omega
    have v := ih (q.below.pop z) (show d ≤ h.2.1-1 by omega)
    exact v.add (Nat.pos_of_ne_zero (mt q.head.mp z.ne')) _ _ _ _

theorem seedPath_path (i b t : ℕ) (h : Pile F) (a : k ≤ d) :
    pathLength (seedPath i b t d h) k = pathLength h k := by
  induction d generalizing h k with
  | zero =>
    interval_cases k
    · rfl
  | succ d ih =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [seedPath_succ,path_add,path_pop h,ih (Pile.pop h) (by omega)]
      rw [seedPath_height]
      omega

theorem seedPath_same (i b t : ℕ) (a : Pile.Same h g) (u : d ≤ h.2.1) :
    seedPath i b t d h = seedPath i b t d g := by
  induction d generalizing h g with
  | zero => rfl
  | succ d ih =>
    have q : 0 < h.2.1 := by omega
    rw [seedPath_succ,seedPath_succ,ih (a.prev q) (by simp only [Pile.pop]; omega),a.len,a.last q]

/-! Insert a marker exactly on the virtual axes. Each old active record preserves its pivot, coefficient and contact data. -/
theorem full_path (i b t d : ℕ) (h : Pile F) :
    pathLength (seedPath i b t d h) (d+1) = pathLength h d + t := by
  induction d generalizing h with
  | zero => rw [path_pop,path_zero,path_zero,add_zero,zero_add];rfl
  | succ d ih =>
    rw [seedPath_succ,path_add,path_pop h,ih (Pile.pop h),add_assoc]
    rw [seedPath_height]
    omega

def anchor (mask : Mem Bool) (ρ len : Mem ℕ) (i : ℕ) (h : Pile F) :=
  if mask i then seedPath i (ρ i) (len i) h.2.1 h else h

def adjusted (n : ℕ) (mask : Mem Bool) (ρ len : Mem ℕ) (u : Fin n → Pile F) :=
  fun i => anchor mask ρ len i.val (u i)

theorem anchor_size (i : ℕ) (h : Pile F) :
    (anchor mask ρ len i h).2.1 = h.2.1 + if mask i then 1 else 0 := by
  unfold anchor
  split
  · rw [seedPath_height]
  rfl

theorem anchor_same (i : ℕ) (u : Pile.Same h g) :
    Pile.Same (anchor mask ρ len i h) (anchor mask ρ len i g) := by
  unfold anchor
  split
  · rw [seedPath_same _ _ _ u le_rfl,u.height]
    exact Pile.Same.refl _
  exact u

theorem anchor_step (mask : Mem Bool) (ρ len : Mem ℕ) (i : ℕ)
    (u : 0 < h.2.1) :
    (anchor mask ρ len i h).1 = h.1 ∧
    (Pile.top (anchor mask ρ len i h)).2 = (Pile.top h).2 ∧
    Pile.Same (anchor mask ρ len i (Pile.pop h)) (Pile.pop (anchor mask ρ len i h)) := by
  unfold anchor
  split
  · rw [← Nat.sub_add_cancel u,seedPath_succ,Pile.top_add]
    exact ⟨rfl,rfl,Pile.previous ..⟩
  exact ⟨rfl,rfl,.refl _⟩

theorem anchor_sums (m : Pile.Sums i.val h) :
    Pile.Sums i.val (anchor mask ρ len i.val h) := by
  unfold anchor
  split
  · exact seedPath_sums _ _ _ _ h
  exact m

theorem anchor_depth (m : TrueDepth h) (w : mask i.val = true → 0 < len i.val) :
    TrueDepth (anchor mask ρ len i.val h) := by
  unfold anchor
  split
  · exact seedPath_depth _ _ _ m (w ‹_›) le_rfl
  exact m

end Bound
end

end NR53.Branched.Rescan.Period
