import NR53.TieLabFeedHandoff

/-! Both ordinary restart paths reset the logarithmic bound used by the sparse archive reader. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Renew.Feed
open Finset Phase Packing Substitute.Pool Ordinary
open NR53.Interval
open Recovery.Extract
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {k : ℕ} {δ : ℝ} {d : Reader F} {r p h u t : ℕ}
variable {a : Settings} {s y : State F}
  {A : Mat F a.1.1 a.1.2} {w : Fin a.1.2 → ℤ} {L : Prices a.1.1 h}
open NR53.Interval.Restarting
variable {c : Fin a.1.2 → ℤ} {n N : ℕ}
open Repair.Actual Phys.Uncut Phys.Uncut.Timeline.Track
variable {issuer : Issuer F} {solver : Sparse.Input F → Sparse.Stage F}
  {E : ℕ} {z : Data F}
open Restart Refill Postorder.Split Contacts.Remap Restitch
variable {T : I → ℝ} {Q : I → ℕ} {m : I → Sheet F} {b : I → Raise.Done F}
  {x : I → Data F} {Y : Sheet F} {out : Raise.Done F}
open Phys.Reader
variable {M : ℕ}

theorem depth_after (issuer : Issuer F) (g : Forest.Solves solver)
    (q : InView (exactSurvey F) a s N A (markedCost c (marked a)) L)
    (v : observeNow a s = true) :
    DepthFit (routine solver (a,s)).2 N := by
  have o := posted issuer g q v
  have l := q.room.span
  apply depth_convert (x:=repaired (frame a s) (leave solver (a,s))) rfl
  · exact o.size.trans (by omega)
  exact o.count.trans (by omega)

def survey (F : Type) [Field F] [DecidableEq F] : Scope F :=
  fun a s N h A w L => exactSurvey F a s N h A w L ∧ DepthFit s N

theorem unpack (q : InView (survey F) a s N A w L) :
    InView (exactSurvey F) a s N A w L :=
  ⟨q.toCurrent,q.room,q.light,q.scope.1⟩

theorem enroll (q : InView (exactSurvey F) a s N A w L) (d : DepthFit s N) :
    InView (survey F) a s N A w L :=
  ⟨q.toCurrent,q.room,q.light,q.scope,d⟩

theorem at_start (q : Current a A w L s) (r : Rescan.Room a s N)
    (t : Rescan.Light s N) (d : DepthFit s N) :
    InView (survey F) (small a s) s N A w L := enroll (at_entry q r t) d

/-! Carry the depth invariant through the ordinary observation controller. -/
theorem lens (v : Decoder k δ d) : Lens (survey F) d := by
  have g := survey_lens v
  constructor
  · intro _ _ _ _ _ _ _ q
    exact g.low (unpack q)
  · intro _ _ _ _ _ _ _ q
    exact g.see (unpack q)
  · intro _ _ _ _ _ _ _ q h
    exact ⟨g.keep (unpack q) h,depth_next h v q.room⟩

theorem updated (issuer : Issuer F) (g : Forest.Solves solver) :
    Repriced (survey F) (routine solver) := by
  constructor
  intro a s N h A c L q v
  obtain ⟨e,j⟩ := (repriced issuer g).adjust (unpack q) v
  exact ⟨e,enroll j (depth_after issuer g (unpack q) v)⟩

theorem reduce (e : needed (survey F) z) : needed (exactSurvey F) z := by
  obtain ⟨⟨N,h,A,c,L,q⟩,v⟩ := e
  exact ⟨⟨N,h,A,c,L,unpack q⟩,v⟩

/-! Numerical archive bounds before and after the repricing pass. -/
abbrev unitPage (u N : ℕ) := Rounds.trimmedPage (1/12) (u^12) N
theorem twelfth : (0:ℝ) < 1/12 := by norm_num

theorem previous (q : InView (survey F) a s N A w L) (l : N ≤ M) (b : 165 ≤ M) :
    Rounds.ArchiveSpace (a.2.1.1^12) M (width s) (height s) (tickets s.2.1.1)
      (Phys.Roll.depth (unroll s.2.1.1)) := by
  refine ⟨q.room.row,q.room.page.trans l,q.room.scale.trans l,b,?_,?_⟩
  · exact q.light.trans (Nat.mul_le_mul (Nat.mul_le_mul (by decide) l) (logFactor_mono l))
  exact q.scope.2.trans (Nat.mul_le_mul_left _ (logFactor_mono l))

theorem following (q : InView (survey F) a s N A w L) (l : N ≤ M) (b : 165 ≤ M) :
    Rounds.ArchiveSpace (a.2.1.1^12) M (width s) (height s) (10*width s) 0 := by
  refine ⟨q.room.row,q.room.page.trans l,q.room.scale.trans l,b,?_,?_⟩
  · have y := q.room.span
    exact (by omega : 10*width s ≤ 165*M).trans
      (Nat.le_mul_of_pos_right _ (logFactor_pos M))
  exact (logFactor_mono (Nat.zero_le M)).trans (Nat.le_mul_of_pos_left _ (by decide))

/-! Bound the reader and compressed exchange at exponent seven thirds. -/
theorem before_bound (q : InView (survey F) a s N A w L) (l : N ≤ M) (b : 165 ≤ M) :
    before (frame a s) ≤ 41020*unitPage a.2.1.1 M := by
  have c : Masks s.1 (selected a s) (live a s) :=
    ⟨fun _ => chosen_iff.symm,fun _ => chosen_iff.symm⟩
  have e : Tight A w L (selected a s) (live a s) (selected a s) (live a s) := .refl q.valid.basis
  have f := previous q l b
  have k := q.room.main
  have t := f.short twelfth
  have m : (M:ℝ) ≤ 41020*unitPage a.2.1.1 M :=
    t.trans (le_mul_of_one_le_left ((Nat.cast_nonneg _).trans t) (by norm_num))
  have r : PressOK (frame a s) := pressOK q.full q.ordered c e
  refine max_le (max_le (f.widen.trans m) ?_) (max_le ?_ ?_)
  · exact (after_room twelfth r).1.trans ((limit_handed twelfth q.full q.ordered c e q.sums).trans
      (f.hand twelfth (by omega)))
  · have j : (Observed.layout (width s) (press (frame a s)).2).count ≤ tickets s.2.1.1 :=
      direct_size s.2.1.1 s.2.1.2.1
    exact (translate_mono (n:=width s) le_rfl j r.clipped.2).trans
      ((f.translated twelfth).trans (mul_le_mul_of_nonneg_right (by norm_num)
        ((Nat.cast_nonneg _).trans t)))
  exact (Nat.cast_le.mpr (show a.1.2 ≤ M by omega)).trans m

/-! Bound both the compressed reconstruction and its final slot directory after a change of owners. -/
theorem reconstruct_le {X : Shrink F} {D : Postorder.Split.Table}
    (u : Rounds.ArchiveSpace r N n p h M)
    (t : X.rows ≤ p) (w : X.width ≤ n) (c : X.count ≤ h) (j : D.1 ≤ 6*p+2) :
    reconstruction (9/4+1/12) X D ≤ 185*Rounds.trimmedPage (1/12) r N := by
  have a := u.high
  have b := u.wide
  have v := Rounds.trimmed_matrix twelfth (by omega : p+(6*p+2)+1 ≤ r)
    (by omega : n+(p+(6*p+2)+1) ≤ N) (by omega : 2*(n+(p+(6*p+2)+1)) ≤ N)
  have y := page_mono (σ:=9/4+1/12) (by norm_num) t w j
  rw [Nat.cast_add_one,mul_comm ((logFactor _:ℝ)+1)] at y
  have m := (translate_mono w c j).trans (u.translated twelfth)
  unfold reconstruction Runs.Short.cost
  linarith only [m,y.trans v]

theorem after_bound (issuer : Issuer F) (g : Forest.Solves solver)
    (q : InView (survey F) a s N A (markedCost c (marked a)) L)
    (v : observeNow a s = true) (l : N ≤ M) (b : 165 ≤ M) :
    after (frame a s) (leave solver (a,s)) ≤ 185*unitPage a.2.1.1 M ∧
    Slim.bookCost (stand solver (a,s)).1 ≤ 499*unitPage a.2.1.1 M := by
  have f := following q l b
  have o := posted issuer g (unpack q) v
  have m : (M:ℝ) ≤ 185*unitPage a.2.1.1 M :=
    (f.short twelfth).trans (le_mul_of_one_le_left
      ((Nat.cast_nonneg _).trans (f.short twelfth)) (by norm_num))
  have k := q.room.main
  have j := o.pages.trans (Nat.le_add_right _ 2)
  refine ⟨max_le ?_ (reconstruct_le f o.rows o.size o.count j),
    (books_bound _ o.size o.rows o.count j).trans (f.book_bound twelfth)⟩
  refine le_trans ?_ m
  change (width s:ℝ) + a.1.2 + a.1.1 + 1 ≤ M
  exact_mod_cast (by omega : width s + a.1.2 + a.1.1 + 1 ≤ M)

/-! Express each standard matrix page in powers of the original twelfth-root scale. -/
def basic (u N : ℕ) := (u:ℝ)^16 * N * (logFactor N:ℝ)^2
def amountDue (E u N : ℕ) := basic u N * (8*(logFactor N:ℝ))^E
def ceiling (E u N : ℕ) := 41020 * amountDue E u N

theorem page_le (u N : ℕ) : unitPage u N ≤ basic u N := by
  apply (Rounds.trimmed_plain ..).trans
  rw [Rounds.pageRate,Nat.cast_pow,← Real.rpow_natCast_mul (Nat.cast_nonneg _),
    show ((12:ℕ):ℝ)*(5/4+1/12) = ((16:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  exact le_rfl

theorem last_power {N : ℕ} (E : ℕ) : 1 ≤ (8*(logFactor N:ℝ))^E :=
  one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by norm_num)
    (Nat.one_le_cast.mpr (logFactor_pos _)))

theorem basic_le (E u N : ℕ) : basic u N ≤ amountDue E u N :=
  le_mul_of_one_le_right (by unfold basic;positivity) (last_power E)

theorem page_bound (E u N : ℕ) : unitPage u N ≤ amountDue E u N :=
  (page_le _ _).trans (basic_le E _ _)

theorem log_le (v : 13*(n+1) ≤ N) : logFactor (Observed.allot n) ≤ 8*logFactor N := by
  apply Observed.log_bound
  unfold Observed.allot
  have y : 20*(n+1)+2 ≤ 2*N := by omega
  exact y.trans (by nlinarith [Nat.zero_le (N^3),Nat.zero_le (N^4)])

end NR53.Branched.Rescan.Renew.Feed
