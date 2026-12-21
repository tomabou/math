import WLMI.Extension.Plug

/-! # Parameterized scalar operations
The extra input D is ordinary data (typically the random defining equation).
It is supplied even at the innermost scalar operations in loops.
-/
noncomputable section
namespace WLMI.Model
variable {K L X Y Z D : Type} [Field K] [DecidableEq K] [Field L] [DecidableEq L]
  {U n : ℕ}

structure Param (K L D : Type) [Field K] [DecidableEq K] where
  kzero : ∀ {X : Type}, Cmd K (D × X) L
  kone : ∀ {X : Type}, Cmd K (D × X) L
  kadd : Cmd K (D × L × L) L
  ksub : Cmd K (D × L × L) L
  kmul : Cmd K (D × L × L) L
  kinv : Cmd K (D × L) L
  test : Cmd K (D × L) Bool

def Param.unit (s : Param K L D) : {X Y : Type} → {f : X → Y} → Atom L f → Cmd K (D × X) Y
  | _,_,_,.copy => .seq (.atom .snd) (.atom .copy)
  | _,_,_,.fst => .seq (.atom .snd) (.atom .fst)
  | _,_,_,.snd => .seq (.atom .snd) (.atom .snd)
  | _,_,_,.nil => .seq (.atom .snd) (.atom .nil)
  | _,_,_,.some => .seq (.atom .snd) (.atom .some)
  | _,_,_,.left => .seq (.atom .snd) (.atom .left)
  | _,_,_,.right => .seq (.atom .snd) (.atom .right)
  | _,_,_,.emptyList => .seq (.atom .snd) (.atom .emptyList)
  | _,_,_,.push => .seq (.atom .snd) (.atom .push)
  | _,_,_,.pop => .seq (.atom .snd) (.atom .pop)
  | _,_,_,.read => .seq (.atom .snd) (.atom .read)
  | _,_,_,.colors => .seq (.atom .snd) (.atom .colors)
  | _,_,_,.entries => .seq (.atom .snd) (.atom .entries)
  | _,_,_,.len => .seq (.atom .snd) (.atom .len)
  | _,_,_,.feq => .seq (.atom .snd) (.atom .feq)
  | _,_,_,.fle => .seq (.atom .snd) (.atom .fle)
  | _,_,_,.val => .seq (.atom .snd) (.atom .val)
  | _,_,_,.index i => .seq (.atom .snd) (.atom (.index i))
  | _,_,_,.inside i => .seq (.atom .snd) (.atom (.inside i))
  | _,_,_,.front => .seq (.atom .snd) (.atom .front)
  | _,_,_,.back => .seq (.atom .snd) (.atom .back)
  | _,_,_,.separate => .seq (.atom .snd) (.atom .separate)
  | _,_,_,.combine => .seq (.atom .snd) (.atom .combine)
  | _,_,_,.quotient => .seq (.atom .snd) (.atom .quotient)
  | _,_,_,.rem => .seq (.atom .snd) (.atom .rem)
  | _,_,_,.nzero => .seq (.atom .snd) (.atom .nzero)
  | _,_,_,.oneNat => .seq (.atom .snd) (.atom .oneNat)
  | _,_,_,.nadd => .seq (.atom .snd) (.atom .nadd)
  | _,_,_,.nmul => .seq (.atom .snd) (.atom .nmul)
  | _,_,_,.ndiv => .seq (.atom .snd) (.atom .ndiv)
  | _,_,_,.nmod => .seq (.atom .snd) (.atom .nmod)
  | _,_,_,.nsub => .seq (.atom .snd) (.atom .nsub)
  | _,_,_,.neq => .seq (.atom .snd) (.atom .neq)
  | _,_,_,.nle => .seq (.atom .snd) (.atom .nle)
  | _,_,_,.izero => .seq (.atom .snd) (.atom .izero)
  | _,_,_,.ionem => .seq (.atom .snd) (.atom .ionem)
  | _,_,_,.iadd => .seq (.atom .snd) (.atom .iadd)
  | _,_,_,.isub => .seq (.atom .snd) (.atom .isub)
  | _,_,_,.ile => .seq (.atom .snd) (.atom .ile)
  | _,_,_,.kzero => s.kzero
  | _,_,_,.kone => s.kone
  | _,_,_,.kadd => s.kadd
  | _,_,_,.ksub => s.ksub
  | _,_,_,.kmul => s.kmul
  | _,_,_,.kinv => s.kinv
  | _,_,_,.test => s.test
  | _,_,_,.zero => .seq (.atom .snd) (.atom .zero)
  | _,_,_,.one => .seq (.atom .snd) (.atom .one)
  | _,_,_,.add => .seq (.atom .snd) (.atom .add)
  | _,_,_,.sub => .seq (.atom .snd) (.atom .sub)
  | _,_,_,.rtimes => .seq (.atom .snd) (.atom .rtimes)
  | _,_,_,.rinv => .seq (.atom .snd) (.atom .rinv)
  | _,_,_,.le => .seq (.atom .snd) (.atom .le)
  | _,_,_,.lt => .seq (.atom .snd) (.atom .lt)
  | _,_,_,.pack => .seq (.atom .snd) (.atom .pack)
  | _,_,_,.unpack => .seq (.atom .snd) (.atom .unpack)
  | _,_,_,.yes => .seq (.atom .snd) (.atom .yes)
  | _,_,_,.no => .seq (.atom .snd) (.atom .no)

structure Param.Spec (s : Param K L D) (U : ℕ) (z : D) : Prop where
  room : 4 ≤ U
  kzero : ∀ {X : Type} (x : X), (s.kzero.run (z,x)).1 = 0 ∧ (s.kzero.run (z,x)).2 ≤ U-1
  kone : ∀ {X : Type} (x : X), (s.kone.run (z,x)).1 = 1 ∧ (s.kone.run (z,x)).2 ≤ U-1
  kadd : ∀ x y, (s.kadd.run (z,x,y)).1 = x+y ∧ (s.kadd.run (z,x,y)).2 ≤ U-1
  ksub : ∀ x y, (s.ksub.run (z,x,y)).1 = x-y ∧ (s.ksub.run (z,x,y)).2 ≤ U-1
  kmul : ∀ x y, (s.kmul.run (z,x,y)).1 = x*y ∧ (s.kmul.run (z,x,y)).2 ≤ U-1
  kinv : ∀ x, (s.kinv.run (z,x)).1 = x⁻¹ ∧ (s.kinv.run (z,x)).2 ≤ U-1
  test : ∀ x, (s.test.run (z,x)).1 = decide (x = 0) ∧ (s.test.run (z,x)).2 ≤ U-1

variable {s : Param K L D} {z : D}

theorem Param.Spec.unit (h : s.Spec U z) {f : X → Y} (a : Atom L f) (x : X) :
    ((s.unit a).run (z,x)).1 = f x ∧ ((s.unit a).run (z,x)).2 ≤ U-1 := by
  have ht := h.room
  have h₁ : 2 ≤ U-1 := by omega
  have h₂ : 3 ≤ U-1 := by omega
  cases a with
  | kzero => exact h.kzero x
  | kone => exact h.kone x
  | kadd => exact h.kadd x.1 x.2
  | ksub => exact h.ksub x.1 x.2
  | kmul => exact h.kmul x.1 x.2
  | kinv => exact h.kinv x
  | test => exact h.test x
  | _ => first | exact ⟨rfl,h₁⟩ | exact ⟨rfl,h₂⟩

def Cmd.reorder (c : Cmd K (D × X × Y) Z) : Cmd K ((D × X) × Y) Z :=
  .seq (.pair (.seq (.atom .fst) (.atom .fst))
    (.pair (.seq (.atom .fst) (.atom .snd)) (.atom .snd))) c

theorem Cmd.reorder_run (c : Cmd K (D × X × Y) Z) (z : D) (x : X) (y : Y) :
    c.reorder.run ((z,x),y) = addCost 7 (c.run (z,x,y)) := rfl

end WLMI.Model

mirror_record WLMI.Model.Param
mirror_code WLMI.Model.Cmd.reorder
end

/-!
# Threading the additional input

A sequence needs two instructions to keep the extra input available.
Reserving these two instructions outside each compiled subprogram
makes the time correspondence exact even under nested alarms.
-/
noncomputable section
namespace WLMI.Model
variable {K L X Y Z D : Type} [Field K] [DecidableEq K] [Field L] [DecidableEq L]
  {U n : ℕ}

def Cmd.wrap (c : Cmd K X Y) := c.delay 2

def Cmd.feed (c : Cmd K (D × X × Y) Z) (U : ℕ) :=
  c.wrap.reorder.delay (toll U 3-7)

def Cmd.thread (s : Param K L D) (U : ℕ) : {X Y : Type} → Cmd L X Y → Cmd K (D × X) Y
  | _,_,.atom a => (s.unit a).uniform (U-1) (pace U*a.ticks-2)
  | _,_,.seq c d => .seq (.pair (.atom .fst) (thread s U c)) (thread s U d)
  | _,_,.pair c d => (Cmd.pair (thread s U c).wrap (thread s U d).wrap).delay (toll U 1-2)
  | _,_,.branch c a b =>
    (Cmd.branch (thread s U c).wrap (thread s U a).wrap (thread s U b).wrap).delay (toll U 1-2)
  | _,_,.option c a b =>
    (Cmd.option (thread s U c).wrap ((thread s U a).wrap.delay 7)
      (thread s U b).wrap.reorder).delay (toll U 2-9)
  | _,_,.sum c a b =>
    (Cmd.sum (thread s U c).wrap (thread s U a).wrap.reorder
      (thread s U b).wrap.reorder).delay (toll U 2-9)
  | _,_,.table n c => (Cmd.table n ((thread s U c).feed U)).delay (toll U 1-2)
  | _,_,.stream n a c =>
    (Cmd.stream n (thread s U a).wrap ((thread s U c).feed U)).delay (toll U 2-2)
  | _,_,.fold n a c =>
    (Cmd.fold n (thread s U a).wrap ((thread s U c).feed U)).delay (toll U 1-2)
  | _,_,.unwind p a c =>
    (Cmd.unwind (thread s U p).wrap (thread s U a).wrap ((thread s U c).feed U)).delay (toll U 2-2)
  | _,_,.repeatUntil n a c =>
    (Cmd.repeatUntil n (thread s U a).wrap ((thread s U c).feed U)).delay (toll U 2-2)
  | _,_,.alarm fuel c => (Cmd.alarm (pace U*fuel) (thread s U c).wrap).delay (toll U 5-2)

theorem Cmd.wrap_run (c : Cmd K X Y) (x : X) : c.wrap.run x = addCost 2 (c.run x) :=
  c.delay_run 2 x

theorem room_toll (U : ℕ) {i : ℕ} (hi : 0 < i) : 9 ≤ toll U i := by
  have hp : 20 ≤ pace U := by unfold pace; ring_nf; omega
  exact le_trans (by omega : 9 ≤ pace U-1) (Nat.le_mul_of_pos_left _ hi)

theorem Cmd.feed_run (c : Cmd K (D × X × Y) Z) (U : ℕ) (z : D) (x : X) (y : Y) :
    (c.feed U).run ((z,x),y) = addCost (toll U 3) (c.wrap.run (z,x,y)) := by
  rw [feed,delay_run,reorder_run]
  simp only [addCost,← Nat.add_assoc,Nat.sub_add_cancel ((by decide : 7 ≤ 9).trans
    (room_toll U (by decide : 0 < 3)))]

theorem Cmd.wrap_delay (c : Cmd K X Y) {i : ℕ} (hi : 0 < i) (x : X) :
    (c.delay (toll U i-2)).wrap.run x = addCost (toll U i) (c.run x) := by
  rw [wrap_run,delay_run]
  simp only [addCost,← Nat.add_assoc,Nat.add_sub_of_le ((by decide : 2 ≤ 9).trans (room_toll U hi))]

private theorem pace_gap (hu : 4 ≤ U) : pace (U-1) + 2 ≤ pace U := by
  unfold pace
  rw [Nat.sub_add_cancel (by omega : 1 ≤ U)]
  ring_nf; omega

variable {s : Param K L D} {z : D}

theorem Param.Spec.atom (h : s.Spec U z) {f : X → Y} (a : Atom L f) (x : X) :
    ((Cmd.atom a).thread s U).wrap.run (z,x) = scaled U ((Cmd.atom a).run x) := by
  have ha := (pace_gap h.room).trans (Nat.le_mul_of_pos_right (pace U) a.ticks_pos)
  rw [Cmd.thread,Cmd.wrap_run,Cmd.uniform_run _ _ (h.unit a x).2 (by omega),(h.unit a x).1]
  exact Prod.ext rfl (Nat.add_sub_of_le (le_trans (Nat.le_add_left ..) ha))

theorem Cmd.wrap_seq (c : Cmd K (D × X) Y) (d : Cmd K (D × Y) Z) (z : D) (x : X) :
    (Cmd.seq (.pair (.atom .fst) c) d).wrap.run (z,x) =
      addCost (c.wrap.run (z,x)).2 (d.wrap.run (z,(c.wrap.run (z,x)).1)) := by
  simp only [wrap_run,run,addCost,Atom.ticks]
  congr 1; omega

end WLMI.Model
end

/-! # Exact cost of a program with an explicit parameter -/
noncomputable section
namespace WLMI.Model
variable {K L X Y Z D : Type} [Field K] [DecidableEq K] [Field L] [DecidableEq L]
  {U n : ℕ}

private theorem beginRun {a : ℕ} {y z : X × ℕ}
    (h : addCost (toll U 1) y = scaled U z) :
    addCost (toll U 2) (addCost (pace U*a+1) y) =
      scaled U (addCost (a+1) z) := by
  have hv := congrArg Prod.fst h
  have ht := congrArg Prod.snd h
  simp only [scaled,addCost,mul_add] at hv ht ⊢
  rw [hv]
  have h1 := toll_rule U 1
  have h2 := toll_rule U 2
  congr 1; omega

theorem Cmd.thread_run {s : Param K L D} {z : D} (h : s.Spec U z) (c : Cmd L X Y) (x : X) :
    (c.thread s U).wrap.run (z,x) = scaled U (c.run x) := by
  induction c with
  | atom a => exact h.atom a x
  | seq c d ih ig =>
    rw [thread,wrap_seq,ih,ig,run]; simp [scaled,addCost,mul_add]
  | pair c d ih ig =>
    simp only [thread,wrap_delay _ (i:=1) (by decide),run,ih,ig,scaled,addCost,mul_add]
    have := toll_rule U 1; congr 1; omega
  | branch c a b ih ia ib =>
    simp only [thread,wrap_delay _ (i:=1) (by decide),run,ih,scaled,addCost]
    have := toll_rule U 1
    cases (c.run x).1 <;> simp [ia,ib,scaled,mul_add] <;> omega
  | option c a b ih ia ib =>
    rw [thread,wrap_run,delay_run,run,ih,run]
    simp only [scaled,addCost]
    have := toll_rule U 2
    have ht := room_toll U (by decide : 0 < 2)
    cases (c.run x).1 <;> simp only [delay_run,reorder_run,ia,ib,scaled,addCost,mul_add] <;> congr 1 <;> omega
  | sum c a b ih ia ib =>
    rw [thread,wrap_run,delay_run,run,ih,run]
    simp only [scaled,addCost]
    have := toll_rule U 2
    have ht := room_toll U (by decide : 0 < 2)
    cases (c.run x).1 <;> simp only [reorder_run,ia,ib,scaled,addCost,mul_add] <;> congr 1 <;> omega
  | table n c ih =>
    simp only [thread,wrap_delay _ (i:=1) (by decide),run,feed_run,ih]
    exact scaled_table (fun i => c.run (x,i))
  | stream n a c ia ih =>
    simp only [thread,wrap_delay _ (i:=2) (by decide),run,feed_run,ih,ia]
    exact beginRun (scaled_stream (fun y => c.run (x,y)) n (a.run x).1)
  | fold n a c ia ih =>
    simp only [thread,wrap_delay _ (i:=1) (by decide),run,feed_run,ih,ia]
    have hh := scaled_fold (U:=U) (fun (i : Fin n) y => c.run (x,i,y))
      (a.run x) (List.finRange n)
    unfold cycleCost at hh
    rw [hh]
    simp only [addCost,scaled,mul_add]
    have := toll_rule U 1; congr 1; omega
  | unwind p a c ip ia ih =>
    simp only [thread,wrap_delay _ (i:=2) (by decide),run,feed_run,ih,ia,ip]
    have hh := beginRun (a:=(p.run x).2+(a.run x).2) (U:=U)
      (scaled_unwind (fun u v y => c.run (x,u,v,y)) (p.run x).1 (a.run x).1)
    rw [mul_add] at hh
    exact hh
  | repeatUntil n a c ia ih =>
    simp only [thread,wrap_delay _ (i:=2) (by decide),run,feed_run,ih,ia]
    exact beginRun (scaled_loop (fun y => c.run (x,y)) n (a.run x).1)
  | alarm fuel c ih =>
    simp only [thread,wrap_delay _ (i:=5) (by decide),run,ih,addCost,scaled]
    have ht := pace_pos U
    simp only [Nat.mul_le_mul_left_iff ht]
    have hm : min (pace U*(c.run x).2) (pace U*fuel) = pace U*min (c.run x).2 fuel := by
      rcases le_total (c.run x).2 fuel with h|h
      · rw [min_eq_left h,min_eq_left (Nat.mul_le_mul_left _ h)]
      · rw [min_eq_right h,min_eq_right (Nat.mul_le_mul_left _ h)]
    rw [hm]
    have := toll_rule U 5
    congr 1; ring_nf; omega

end WLMI.Model
end
