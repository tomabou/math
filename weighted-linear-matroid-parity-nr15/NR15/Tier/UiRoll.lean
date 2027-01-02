import NR15.Tier.UhRoll

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Reader.Collect.Balance.Detail
open Roll Finset Front Wedge Wedge.Spin Wedge.Spin.Fold Branched.Reduce
open scoped Classical
variable {F : Type} [Field F] {n k m e j q b : ℕ}
  {z : Layer F} {i : Fin n} {h : Pile F} {s : ℤ}
  {x y : Slip F (Fin n)} {xs ys us vs : List (Slip F (Fin n))}
  {t u : Replace.Packet F} {ι : Type*} {f : ℤ → F}

open Branched.Rescan.Period NR15.Flag NR15.Flag.Glass
variable [DecidableEq F]

theorem keep_top (d : 0 < h.2.1) (r : k ≤ h.2.1 - 1) (j : ℕ) :
    savedName h j k = savedName h.pop h.top.2.1 k ∧
    heightAt h k = heightAt h.pop k := by
  simp only [savedName,heightAt,Pile.pop,Pile.top,Pile.datum,
    ite_eq_right (show k ≠ h.2.1 by omega)]
  by_cases v : k = h.2.1-1
  · subst k; simp
  simp [v]

structure Sequence (t : Replace.Packet F) (i : Fin n) (h : Pile F) (j q : ℕ) : Prop where
  size : h.2.1 = Glass.depth t i.val q
  stages : ∀ k < q, has t i.val k = true →
    savedName h j (Glass.depth t i.val k + 1) = (t.2.1.2 k).1 ∧
    heightAt h (Glass.depth t i.val k + 1) = (t.2.1.2 k).2.2.2.1.toNat ∧
    (h.2.2 (Glass.depth t i.val k)).2.2.1 =
      t.2.2 k i.val - if decide (i.val = (t.2.1.2 k).1) then 1 else 0

theorem Traced.sequence (a : Traced i h j xs) (r : Read (Branched.orderTag n t) 0 xs) :
    Sequence t i h j xs.length := by
  induction a with
  | nil b =>
    refine ⟨by simp [Glass.depth,b],?_⟩
    intro k u; simp at u
  | @out h j x xs b a ih =>
    obtain ⟨g,r⟩ := r
    rw [zero_add] at g
    have y := ih r
    have e : has t i.val xs.length ≠ true := fun m => b ((g.area i).mp m)
    rw [List.length_cons]
    refine ⟨by rw [Glass.depth_succ,ite_eq_right e,add_zero,y.size],?_⟩
    intro k l v
    have f : k ≠ xs.length := by rintro rfl;exact e v
    exact y.stages _ (by omega) v
  | @hit h j x xs b d p w v c a ih =>
    obtain ⟨g,r⟩ := r
    rw [zero_add] at g
    have y := ih r
    have e : has t i.val xs.length = true := (g.area i).mpr b
    have u : Glass.depth t i.val xs.length = h.2.1-1 := y.size.symm
    rw [List.length_cons]
    refine ⟨by rw [Glass.depth_succ,ite_eq_left e,u];omega,?_⟩
    intro k l t₀
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|b
    · have q : (t.2.1.2 xs.length).1 = x.center.val := g.pin
      have f : t.2.2 xs.length i.val = x.values i := (has_note.mp g).2.row i
      have y : (t.2.1.2 xs.length).2.2.2.1 = (h.1:ℤ) := g.time.trans w
      rw [u,Nat.sub_add_cancel d,savedName,ite_eq_left rfl,heightAt,ite_eq_left rfl,
        y,Int.toNat_natCast,q,f,c]
      simp only [decide_eq_true_eq,Fin.val_inj,true_and]
      exact v.symm
    have r := (Glass.depth_lt t₀ b).trans_eq u
    obtain ⟨q,l⟩ := keep_top d r j
    rw [q,l]
    exact y.stages _ b t₀

theorem rolled (g : Rapid.Good n z) (i : Fin n) (m : TrueDepth (z.2.2 i.val)) :
    Glass.Slots (extract z) i.val (z.2.2 i.val) (z.1.2.1 i.val)
      (savedName (z.2.2 i.val) (z.1.2.1 i.val) 0) := by
  obtain ⟨xs,t,r⟩ := trace g
  have u := (r i).sequence t.2
  rw [← t.1] at u
  refine ⟨u.size,rfl,?_,fun _ h v => (u.stages _ h v).1,
    fun _ h v => (u.stages _ h v).2.1,fun _ h v => (u.stages _ h v).2.2⟩
  unfold heightAt
  split
  next e => exact m.head.mpr e.symm
  next e => exact (m.below _ (Nat.pos_of_ne_zero (Ne.symm e))).mpr rfl

end NR53.Phys.Reader.Collect.Balance.Detail
