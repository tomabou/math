import NR15.Flag.Inspect

/-! Common page charge before and after the batch, independent of the
actual number of observations and the shape of the exposed forest. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Inspect
open NR53 NR53.Branched NR53.Phys NR53.Phys.Uncut NR53.Front
open NR53.Substitute.Pool NR53.Ordinary NR53.Repair.Actual NR53.Repair.Actual.Forest
open NR53.Branched.Rescan.Renew
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {t : Digit.Stage F} {s : Digit.Frame F} {u : Mem Bool}
  {V : Selection t.pairs} {k n h : ℕ} {δ : ℝ}
  {solver : Sparse.Input F → Sparse.Stage F} {issuer : Issuer F}

open Restart Refill Postorder.Split Contacts.Remap Restitch Reader
variable {q : ℕ}

theorem reconstruct {r N n p h M : ℕ} {X : Branched.Shrink F} {D : Postorder.Split.Table}
    (u : Rounds.ArchiveSpace r N n p h M) (d : 0 < δ)
    (t : X.rows ≤ p) (w : X.width ≤ n) (c : X.count ≤ h) (j : D.1 ≤ 6*p+2) :
    reconstruction (9/4+δ) X D ≤ 185*Rounds.trimmedPage δ r N := by
  have a := u.high
  have b := u.wide
  have v := Rounds.trimmed_matrix d (by omega : p+(6*p+2)+1 ≤ r)
    (by omega : n+(p+(6*p+2)+1) ≤ N) (by omega : 2*(n+(p+(6*p+2)+1)) ≤ N)
  have y := page_mono (σ:=9/4+δ) (by linarith) t w j
  rw [Nat.cast_add_one,mul_comm ((logFactor _:ℝ)+1)] at y
  have m := (translate_mono w c j).trans (u.translated d)
  unfold reconstruction Runs.Short.cost
  linarith only [m,y.trans v]

local notation "Y" => sheet t s
local notation "B" => setup t s u k
local notation "M" => Renew.bill δ h n q

variable (a : Allowed t s u k V) (d : 0 < δ) (r : t.rows ≤ h*h)
    (p : t.pairs+h*h ≤ n) (z : Renew.Small s (200*n)) (b : h ≤ q*q)
include a d r p z b

theorem Allowed.short : ((200*n:ℕ):ℝ) ≤ M := by
  have hh : 0 < h := Nat.pos_of_ne_zero (by intro e;rw [e] at r;have := t.bounds;omega)
  have w := (a.ready.room r p z).short d
  exact (w.trans (le_mul_of_one_le_left ((Nat.cast_nonneg _).trans w) (by norm_num : (1:ℝ) ≤ 41020))).trans
    (Renew.bound hh b _ n)

theorem Allowed.incoming : Feed.PreFee Y δ M := by
  have hh : 0 < h := Nat.pos_of_ne_zero (by intro e;rw [e] at r;have := t.bounds;omega)
  have w := a.ready.room r p z
  have x := a.ready
  have q : PressOK Y := pressOK x.initial.full x.initial.ordered (Renew.masks t s.1.1) x.changes
  refine ⟨?_,(after_room d q).1.trans ((x.billing d).time.trans (x.rate r p z b d)),?_⟩
  · refine le_trans ?_ (a.short d r p z b)
    change (Digit.width s:ℝ)+1 ≤ _
    have sz : Digit.width s ≤ 2*(t.pairs+t.rows) := x.initial.span
    have := t.bounds
    exact_mod_cast (by omega : Digit.width s + 1 ≤ 200*n)
  have j : (Observed.layout (Digit.width s) (press Y).2).count ≤ tickets (Renew.board s) :=
    direct_size _ _
  have v := (translate_mono (n:=Digit.width s) le_rfl j q.clipped.2).trans (w.translated d)
  exact (v.trans (mul_le_mul_of_nonneg_right (by norm_num)
    ((Nat.cast_nonneg _).trans (w.short d)))).trans (Renew.bound hh b _ n)

theorem Allowed.outgoing (j : Issuer F) (g : Solves solver) :
    Feed.PostFee Y ((B).done solver) δ M := by
  have hh : 0 < h := Nat.pos_of_ne_zero (by intro e;rw [e] at r;have := t.bounds;omega)
  have o := a.posted j g
  have l := a.ready.room r p z
  refine ⟨le_trans ?_ (a.short d r p z b),?_⟩
  · change (Digit.width s:ℝ)+t.pairs+t.rows+1 ≤ _
    have sz : Digit.width s ≤ 2*(t.pairs+t.rows) := a.ready.initial.span
    have := t.bounds
    exact_mod_cast (by omega : Digit.width s + t.pairs+t.rows + 1 ≤ 200*n)
  have l' : Rounds.ArchiveSpace (40*(h*h)) (200*n) (Digit.width s) (Digit.height s)
      (10*Digit.width s) (Roll.depth (unroll (Renew.board s))) := by
    obtain ⟨g,h,m,w,_,x⟩ := l
    exact ⟨g,h,m,w,(by omega : 10*Digit.width s ≤ 165*(200*n)).trans
      (Nat.le_mul_of_pos_right _ (logFactor_pos _)),x⟩
  refine le_trans (reconstruct (X:=(Feed.profile Y ((B).done solver)).1.1) (D:=(Feed.profile Y ((B).done solver)).2.1) l' d o.rows o.size o.count (o.pages.trans (Nat.le_add_right _ 2))) ?_
  exact (mul_le_mul_of_nonneg_right (show (185:ℝ) ≤ 41020 by norm_num)
    ((Nat.cast_nonneg _).trans (l.short d))).trans (Renew.bound hh b _ n)

end NR15.Flag.Inspect
