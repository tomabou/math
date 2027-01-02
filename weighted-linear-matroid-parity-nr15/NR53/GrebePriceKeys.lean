import NR53.GrebeCutForest
import NR53.InitLabPeriodStripAt
import NR53.InitLabPeriodTrim
import NR53.OrioleRootFrame

/-! Deleting the identity card at a virtual leaf replays exactly the old cards above its cut. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Finset Front Phys Skew Skew.Hubs Wedge Matrix Bands Phys.Bands.Level Tables
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n r D H d e t : ℕ} {i j k : Fin n} {x y : Cabinet F} {a : Tables}
  {L G : Set (Fin n)} {s p : Fin n → ℤ} {C C' : Matrix (Fin n) (Fin n) F}
  {root : Fin n → Fin n} {P : FamilyOut F (Fin n)}
  {u u' : Fin n → Pile F} {T v f : Fin n → Fin n → F} {B : Plate F n}
open Phys.Reader
variable {h : Pile F} {c : Stock F}
namespace Projection

theorem drop_card (i b d : ℕ) (h : Pile F) :
    replayUpper i d (reroot i b d h) = replayUpper i d h := by
  induction d generalizing h with
  | zero => rfl
  | succ d ih =>
    rw [over_succ,over_succ,← over_same _ _ (reroot_prev i b d h)
      (by rw [reroot_height];omega),ih,reroot_len,reroot_top]

theorem read_card (i b pin d : ℕ) (h : Pile F) :
    savedName (reroot i b d h) pin 0 = b := by
  induction d generalizing h pin with
  | zero => simp [reroot_zero,virtualPile,savedName,Pile.add,blankPile,store]
  | succ d ih => rw [reroot_succ,push_name _ _ _ _ _ _ _ (Nat.zero_le _),ih]

theorem over_price (q : Verified x C root s)
    (g : i ∈ cell x d j) (l : d + t ≤ Level.depth x i.val) :
    originalPrice i j (outside x d i) (replayUpper i.val t (past x d i)) =
      outside x (d+t) i := by
  induction t generalizing d j with
  | zero =>
    change originalPrice i j (outside x d i) (blankPile F) = _
    simp [originalPrice,blankPile,Phys.adjust,buried]
  | succ t ih =>
    obtain ⟨k,w⟩ := (q.layer (d+1)).covers i (show d+1 ≤ Level.depth x i.val by omega)
    have e : (Pile.top (past x d i)).2.1 = k.val := (next_label _ _ _).trans w.2
    have a := ih w (show d+1+t ≤ Level.depth x i.val by omega)
    rw [outside_next g,past_lower,show d+1+t = d+(t+1) by omega] at a
    rw [over_succ,e,← a]
    rw [← original_add i j k _ (past x d i).1 (Pile.top (past x d i)).2.2.1
      (Pile.top (past x d i)).2.2.2,add_sub_cancel_right]
    rfl

/-! The price of the stripped virtual axis is its old price just outside the cut. -/
section

structure Match (n : ℕ) (c : Stock F) (a : Tables) : Prop where
  size : c.1.1.1 = n
  flags : ∀ i : Fin n, c.virtual i.val = inVirtual a i.val

variable (m : Match n c (tables n r D H x))
include m

theorem Match.uncovered (h : c.virtual i.val ≠ true) :
    leafPrice n (c.strip (trimmed n (tables n r D H x) x)) i = leafPrice n x i := by
  rw [Stock.strip_leaf m.size h,leafPrice,leafPrice,startPrices,startPrices]
  simp only [piles,trimmed_at,rebuilt,← m.flags,ite_eq_right h]
  rfl

theorem Match.covered (q : Verified x C root s) (z : r ≤ n) (v : Virtual r H x D d j)
    (g : i ∈ cell x d j) :
    leafPrice n (c.strip (trimmed n (tables n r D H x) x)) i = outside x d i := by
  have o := q.member_data v.1 g r H
  have e := (in_virtual q z).mpr ⟨j,d,v,g⟩
  rw [leafPrice,startPrices,Stock.strip_at m.size,m.flags,piles,trimmed_at,
    rebuilt,ite_eq_left e,o.1,o.2.1,clipped,ite_eq_left e,reroot_height,
    Nat.add_sub_cancel,drop_card]
  have w : i ∈ cell x 0 (currentPin n x i) := by rw [level_zero q];rfl
  have a := over_price q w (t:=d) (by simpa using g.1)
  rw [Nat.zero_add,show outside x 0 i = x.1.1.1.2 i.val by simp [outside,priceAt]] at a
  exact a

end

/-! Virtual bottom names physically read from the last slot have exactly the orientation of the cut pivot. -/
section
variable (q : Verified x C root s) (z : r ≤ n)

include q z

theorem named (v : Virtual r H x D d j) (g : i ∈ cell x d j) (a : Fin n → Fin n) :
    Bottom.readPin n (trimmed n (tables n r D H x) x) a i = j := by
  have w := (in_virtual q z).mpr ⟨j,d,v,g⟩
  have o := q.member_data v.1 g r H
  have e : savedName (piles n (trimmed n (tables n r D H x) x) i) (a i).val 0 = j.val := by
    rw [piles,trimmed_at,rebuilt,ite_eq_left w,o.1,o.2.1,read_card]
  unfold Bottom.readPin Bottom.pin
  rw [e,dite_eq_left j.isLt]

theorem class_read (fix : ∀ i, root (root i) = root i) {a : Fin n → Fin n}
    (b : Inverse x C root r D H T)
    (keys : currentPin n x = a) (w : Phys.View C root (piles n x) a C' f)
    (v : Virtual r H x D d j) :
    part (Bottom.readPin n (trimmed n (tables n r D H x) x) a) j = cell x d j := by
  have u := forest q z fix b keys w
  ext i
  change Bottom.readPin _ _ _ i = j ↔ _
  conv_lhs => rhs;rw [← named q z v v.1.held a]
  exact (Bottom.fibre u _ _).trans (by rw [gather q z v v.1.held,fibre q z fix v])

theorem flags (m : Match n c (tables n r D H x))
    (fix : ∀ i, root (root i) = root i) {a : Fin n → Fin n}
    (b : Inverse x C root r D H T)
    (keys : currentPin n x = a) (w : Phys.View C root (piles n x) a C' f) (i : Fin n) :
    c.virtual i.val =
      c.virtual (Bottom.readPin n (trimmed n (tables n r D H x) x) a i).val := by
  rw [m.flags,m.flags]
  have u := forest q z fix b keys w
  exact ((visible q z fix D H i).symm.trans
    ((congrArg (fun a : Fin n => inVirtual (tables n r D H x) a.val)
      (Bottom.read u i).2.1.symm).trans (visible q z fix D H _)))

end

end Projection

end NR53.Branched.Rescan.Period
