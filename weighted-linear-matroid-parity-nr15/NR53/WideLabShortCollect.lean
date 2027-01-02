import NR53.WideLabShortPricing
import NR53.CableOutput

/-! An adaptive run request from the bounded-height assembly. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Replace.Partial
open Finset Nested
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {n i j k d t : ℕ} {w : Grove} {f : Rule F} {V : Grid F} {b : Bool}
  {r : Change F} {a : Ids} {x : Mem F}

section
open Postorder
variable {s : ℝ}

theorem paid_input (P : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 < s)
    (z : ι → Postorder.Job F) (d : ι → ℕ) (pos : ∀ i, 0 < (z i).count)
    (good : ∀ i, Grounded (z i) (d i)) :
    Paid F z (fun i => (z i).arg) (fun i => charge s (z i) (d i)) := by
  have m (i) := (slot_room s (z i) (d i))
  have b := (Job.enough z).grow m
  have y := Paid.input (F:=F) (a:=z) (T:=fun i => charge s (z i) (d i))
  have a := (Job.paid_actions z).mono m
  have g := ((Job.paid_signed z).mono m).pair ((Fixed.bit false).empty.paid z b)
  have v := (y.pair (paid_table P hs z d good pos)).seq ((Job.paid_vectors z).mono m)
  exact (y.fst.fst.pair (y.fst.snd.fst.fst.pair (a.pair ((Job.paid_bids z).mono m)))).pair (g.pair v)

theorem paid_task (P : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 < s)
    (q : ι → Postorder.Job F × Grid ℤ)
    (d : ι → ℕ) (pos : ∀ i, 0 < (q i).1.count) (good : ∀ i, Grounded (q i).1 (d i)) :
    Paid F q (fun i => (q i).1.together (q i).2)
      (fun i => charge s (q i).1 (d i)) := by
  let z := fun i => (q i).1
  have a := Paid.input (F:=F) (a:=q) (T:=fun i => charge s (z i) (d i))
  have b := (Job.enough z).grow (fun i => (slot_room s (z i) (d i)))
  have v := (a.fst.seq (paid_input P hs z d pos good)).pair a.snd
  have w := Fixed.var (F:=F) (X:=Adaptive.Input F × Grid ℤ)
  have f := Fixed.var (F:=F) (X:=(Adaptive.Input F × Grid ℤ) × ℕ)
  have row := (f.fst.fst.fst.snd.snd.fst.get f.snd).pair (f.fst.snd.get f.snd)
  have base := (((Fixed.bit (F:=F) (X:=Adaptive.Input F × Grid ℤ) false).empty.pair
    ((Fixed.int 0).pair (Fixed.int 0))).pair (Fixed.int 0).empty)
  have n (i) : ((z i).count:ℝ) ≤ charge s (z i) (d i) :=
    (le_add_of_nonneg_right zero_le_one).trans (((z i).sizes.1).trans (slot_room s (z i) (d i)))
  have r := v.seq (w.fst.fst.fst.payTab base row _ b n)
  have l := Fixed.var (F:=F) (X:=Postorder.Job F)
  have u := Fixed.var (F:=F) (X:=Postorder.Job F × ℕ)
  have b₀ := a.fst.seq (l.fst.fst.payTab (Fixed.int 0).empty
    (u.fst.fst.snd.fst.snd.get u.snd).snd.fst _ b n)
  exact (v.fst.fst.fst.pair (v.fst.fst.snd.fst.pair (r.pair b₀))).pair v.fst.snd

end

/-! Adaptive displacements are again supported inside their slots. -/
section
open Adaptive

section
variable {q : Delayed.Task F}

abbrev act (q : Delayed.Task F) :=
  ballot (F:=F) (q.1.2.1,Delayed.plan q) q.1.2.2.2

abbrev news (q : Delayed.Task F) :=
  action false (act q) (Delayed.data q)

structure Scoped (w : Grove) (q : Delayed.Task F) (d : ℕ) : Prop where
  sound : w.Sound
  low : w.Low d
  slots : q.1.1 = w.count
  width : q.1.2.1 = w.width
  target : ∀ j < w.count, Covers w j (Delayed.data q j)
  placed : ∀ j < w.count, (news q j).1 ∈ w.area j

theorem Scoped.written (v : Scoped w q d) : Indexed w (news q) := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro b
    let z := seq false (act q) (Delayed.data q) j (Delayed.data q j)
    have c : Covers w j z := by
      suffices ∀ k ≤ j, Covers w j
          (seq false (act q) (Delayed.data q) k (Delayed.data q j)) from this _ le_rfl
      intro k e
      induction k with
      | zero => exact v.target j b
      | succ k g =>
        exact closed v.sound (ih k e (Nat.lt_trans e b)) e b (g (by omega))
    have p := v.placed j b
    refine ⟨p,?_⟩
    intro i a
    have t : i ≠ (news q j).1 := fun h => a (h.symm ▸ p)
    change tab 0 q.1.2.1 (fun k => unit F (news q j).1 k -
      ratio (Delayed.plan q j) z (news q j).1 k) i = 0
    by_cases u : i < q.1.2.1
    · rw [tab_in _ _ u,unit,ite_eq_right t,ratio,c i a,zero_div,ite_self,sub_zero]
    exact tab_out _ _ (le_of_not_gt u)

abbrev track (q : Delayed.Task F) (i : ℕ) :=
  tab ((0,fun _ => 0) : Change F) i (news q)

def state (q : Delayed.Task F) (i : ℕ) :=
  (track q i,Delayed.guides q i)

theorem advance_value (q : Delayed.Task F) (i : ℕ) :
    Delayed.step q.1 (Delayed.guides q i) i (seq false (act q) (Delayed.data q) i
      (Delayed.data q i)) = (news q i,Delayed.guides q (i+1)) :=
  (followed (Delayed.step q.1) (Delayed.data q) q.2.1).apply i

/-! The current accumulator is available before the adaptive guide test. -/
abbrev Kit (F : Type) := Grove × Mem Ids × Delayed.Line × Guides × Grid F
abbrev Record (F : Type) := Mem (Change F) × Guides

def kit (w : Grove) (q : Delayed.Task F) : Kit F :=
  (w,lists w,q.1,q.2.1,Delayed.data q)

def acted (q : Delayed.Task F) (j : ℕ) :=
  seq false (act q) (Delayed.data q) j (Delayed.data q j)

theorem paid_step (q : ι → Delayed.Task F) (p : ∀ i, 0 < (q i).1.2.1) (j : ι → ℕ) :
    Paid F (fun i => ((q i).1,Delayed.guides (q i) (j i),j i,acted (q i) (j i)))
      (fun i => (news (q i) (j i),Delayed.guides (q i) (j i+1)))
      (fun i => ((q i).1.2.1:ℝ)) := by
  have u := Delayed.paid_step (F:=F) (fun i => (q i).1) p
  unfold Adaptive.Table.Calls at u
  exact (u.pull (fun i => (i,Delayed.guides (q i) (j i),j i,acted (q i) (j i)))).congr
    (fun i => advance_value _ _)

def stepArg (w : Grove) (q : Delayed.Task F) (i : ℕ) :=
  ((kit w q,i),state q i)

set_option maxHeartbeats 900000 in
theorem paid_acted (w : ι → Grove) (q : ι → Delayed.Task F)
    (d i : ι → ℕ) (g : ∀ l, Scoped (w l) (q l) (d l))
    (h : ∀ l, i l < (w l).count) :
    Paid F (fun l => stepArg (w l) (q l) (i l)) (fun l => acted (q l) (i l))
      (fun l => rowFare (w l) (news (q l)) (i l)) := by
  let E := fun l => stepArg (w l) (q l) (i l)
  let T := fun l => rowFare (w l) (news (q l)) (i l)
  have b : Budget T := fun _ => (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans
    (fare_min ..)
  have v := Fixed.var (F:=F) (X:=(Kit F × ℕ) × Record F)
  have u := v.fst.fst
  have k := v.fst.snd
  have r := (k.pair (u.fst.snd.snd.fst.get k)).pair
    (u.snd.fst.pair (v.snd.fst.pair (u.snd.snd.snd.snd.get k)))
  exact (r.paid E b).seq (paid_sequence false w i (fun l => track (q l) (i l))
    (fun l => Delayed.data (q l)) (fun l => act (q l)) h
    (fun l => (g l).sound) (fun l => (g l).written)
    (fun l _ e => tab_in (0,fun _ => 0) (news (q l)) e)
    (fun l => (g l).target _ (h l)))

/-! Charge every update to the actual pivot and its ancestor masks. -/
set_option maxHeartbeats 900000 in
theorem paid_record (w : ι → Grove) (q : ι → Delayed.Task F)
    (d i : ι → ℕ) (g : ∀ l, Scoped (w l) (q l) (d l))
    (h : ∀ l, i l < (w l).count) (p : ∀ l, 0 < (q l).1.2.1) :
    Paid F (fun l => stepArg (w l) (q l) (i l))
      (fun l => state (q l) (i l+1)) (fun l => rowFare (w l) (news (q l)) (i l)) := by
  let E := fun l => stepArg (w l) (q l) (i l)
  let T := fun l => rowFare (w l) (news (q l)) (i l)
  have b : Budget T := fun _ => (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans
    (fare_min ..)
  have a := Paid.input (F:=F) (a:=E) (T:=T)
  have t := paid_acted w q d i g h
  have r := a.fst.fst.snd.snd.fst.pair (a.snd.snd.pair (a.fst.snd.pair t))
  have c := r.seq ((paid_step q p i).mono (fun l => by
    rw [(g l).width]
    exact (le_add_of_nonneg_right zero_le_one).trans (fare_min ..)))
  have y := Fixed.var (F:=F) (X:=(Mem (Change F) × ℕ) × Change F)
  have e := ((a.snd.fst.pair a.fst.snd).pair c.fst).thenFixed
    (y.fst.fst.put y.fst.snd y.snd) b
  exact (e.congr (f:=fun l => track (q l) (i l+1))
    (fun _ => tab_succ ..)).pair c.snd

theorem paid_chain (w : ι → Grove) (q : ι → Delayed.Task F)
    (d : ι → ℕ) (g : ∀ l, Scoped (w l) (q l) (d l))
    (p : ∀ l, 0 < (q l).1.2.1) :
    Paid F (fun l => kit (w l) (q l)) (fun l => state (q l) (w l).count)
      (fun l => effort (w l) (d l)) := by
  let T := fun l => effort (w l) (d l)
  let X := fun l => kit (w l) (q l)
  let n := fun l => (w l).count
  have b : Budget T := fun l => (Grove.enough w l).trans (effort_min ..)
  refine Paid.amortized (n:=n) (s:=fun l => state (q l))
    (U:=fun l => rowFare (w l) (news (q l))) b
    (fun _ _ _ => (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (fare_min ..)) 1 ?_
    Paid.input.fst.fst.fst ?_ ?_
  · intro l
    rw [Nat.cast_one,one_mul]
    exact sumFare (g l).written (g l).low
  · have v := ((Fixed.num 0).pair (Fixed.lit (F:=F) 0).empty).empty.paid X b
    exact (v.congr (f:=fun l => track (q l) 0)
      (fun _ => by funext j; simp [track])).pair Paid.input.snd.snd.snd.fst
  exact paid_record (fun j : Tick n => w j.1) (fun j => q j.1) (fun j => d j.1)
    (fun j => j.2.val) (fun j => g j.1) (fun j => j.2.isLt) (fun j => p j.1)

/-! Reconstitute the padded output exactly, including the singleton case. -/
def fill (q : Delayed.Task F) (i : ℕ) :=
  let a := state q q.1.1
  if i < q.1.1 then a.1 i else
    (Delayed.step q.1 a.2 i (fun _ => 0)).1

theorem filled (q : Delayed.Task F) (i : ℕ) : fill q i = news q i := by
  unfold fill state
  dsimp only
  split
  next e => exact tab_in (0,fun _ => 0) (news q) e
  next e =>
    have a := advance_value q i
    have z : acted q i = 0 := by
      have u : Delayed.data q i = 0 := by
        simp [Delayed.data,rectangle,tab,e]
        rfl
      rw [acted,u,map_zero]
    change Delayed.step q.1 _ i (acted q i) = _ at a
    rw [z,Delayed.after q (le_of_not_gt e)] at a
    exact congrArg Prod.fst a

theorem padded_news (x : Delayed.Task F) :
    Answers false (act x) (Delayed.data x) (2^Nat.clog 2 x.1.1) (Delayed.solve x).1 := by
  have p (i) : Pad (2*x.1.2.1) (Delayed.data x i) := by
    intro j h
    have l : x.1.2.1 ≤ j := by omega
    by_cases e : i < x.1.1 <;> simp [Delayed.data,rectangle,tab,e,Nat.not_lt.mpr l]
  have e (u : Guides) (i : ℕ) (z : Mem F) : Pad (2*x.1.2.1) (Delayed.step x.1 u i z).1.2 := by
    intro j h
    exact pad_ballot (x.1.2.1,fun _ => Delayed.direct x.1.2.1 u (x.1.2.2.1 i)) x.1.2.2.2 i z j (by dsimp;omega)
  obtain ⟨w,_⟩ := reported (d:=Nat.clog 2 x.1.1) e p x.2.1
  rw [Delayed.frozen_eq] at w
  exact w

def allChanges (q : Delayed.Task F) := tab ((0,fun _ => 0) : Change F)
  (2^Nat.clog 2 q.1.1) (fill q)

theorem exact_padding (q : Delayed.Task F) (p : 0 < q.1.1) :
    (Delayed.solve q).1.1 = if q.1.1 = 1 then (fun _ => allChanges q 0)
      else allChanges q := by
  have a (i) (u : i < 2^Nat.clog 2 q.1.1) :
      (Delayed.solve q).1.1 i = allChanges q i := by
    rw [allChanges,tab_in _ _ u,filled]
    exact (padded_news q i u).1
  by_cases h : q.1.1 = 1
  · rw [ite_eq_left h,← a 0 (p.trans_le (Nat.le_pow_clog (by decide) _))]
    have e : Nat.clog 2 q.1.1 = 0 := by simp [h]
    unfold Delayed.solve
    rw [e]
    rfl
  rw [ite_eq_right h]
  funext i
  by_cases u : i < 2^Nat.clog 2 q.1.1
  · exact a i u
  rw [allChanges,tab_out _ _ (le_of_not_gt u)]
  have v : Nat.clog 2 q.1.1 ≠ 0 := by
    have t := Nat.le_pow_clog (by decide : 1 < 2) q.1.1
    intro e
    rw [e,pow_zero] at t
    omega
  obtain ⟨d,e⟩ := Nat.exists_eq_succ_of_ne_zero v
  rw [e,pow_succ,mul_two] at u
  simp [Delayed.solve,e,Adaptive.run,merge,append,tab,u]

end

/-! Fill padding with zero-input transitions on the terminal guide state. -/
abbrev EndRecord (F : Type) := Delayed.Line × Record F

abbrev tailData (q : Delayed.Task F) : EndRecord F :=
  (q.1,state q q.1.1)

theorem paid_fill (q : ι → Delayed.Task F) (j : ι → ℕ) (p : ∀ i, 0 < (q i).1.2.1) :
    Paid F (fun i => (tailData (q i),j i)) (fun i => fill (q i) (j i))
      (fun i => ((q i).1.2.1:ℝ)) := by
  let X := fun i => (tailData (q i),j i)
  let t := fun i => decide (j i < (q i).1.1)
  have b := Budget.of_nat p
  have v := Fixed.var (F:=F) (X:=EndRecord F × ℕ)
  refine (Paid.choose (t:=t) (b:=fun i => (tailData (q i)).2.1 (j i))
    (d:=fun i => (Delayed.step (q i).1 (tailData (q i)).2.2 (j i) (fun _ => 0 : Mem F)).1)
    b ((v.snd.lt v.fst.fst.fst).paid X b)
    ((v.fst.snd.fst.get v.snd).paid _ (fun i => b i)) ?_).congr
    (fun i => by simp only [fill,t,decide_eq_true_eq])
  let M := {i // t i = false}
  have u := Delayed.paid_step (F:=F) (fun i : M => (q i).1) (fun i => p i)
  unfold Adaptive.Table.Calls at u
  exact ((v.fst.fst.pair (v.fst.snd.snd.pair (v.snd.pair (Fixed.lit 0).empty))).paid _
    (fun i : M => b i)).seq ((u.pull
      (fun i : M => (i,(tailData (q i)).2.2,j i,(fun _ => 0 : Mem F)))).fst)

def padBill (q : Delayed.Task F) : ℝ := ((q.1.1:ℝ)+1)*(q.1.2.1+q.1.1+1:ℝ)

theorem pad_floor (q : Delayed.Task F) : (q.1.1:ℝ)+1 ≤ padBill q := by
  exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_left (by positivity))

theorem width_floor (q : Delayed.Task F) : (q.1.2.1:ℝ) ≤ padBill q := by
  refine (le_add_of_nonneg_right (Nat.cast_nonneg (α:=ℝ) q.1.1)).trans ?_
  exact (le_add_of_nonneg_right zero_le_one).trans
    (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_left (by positivity)))

/-! Compute the padding length and restore the exact effect array. -/
theorem panel_floor (q : Delayed.Task F) :
    ((q.1.1:ℝ)*q.1.2.1) ≤ padBill q := by
  unfold padBill
  gcongr <;> linarith [Nat.cast_nonneg (α:=ℝ) q.1.1]

theorem paid_sizing (q : ι → Delayed.Task F) :
    Paid F (fun i => tailData (q i)) (fun i => (2:ℕ)^Nat.clog 2 (q i).1.1)
      (fun i => padBill (q i)) := by
  obtain ⟨C,p⟩ := size_code F (by decide : 1 < 2) 2
  have e : Paid F (fun i => (q i).1.1) (fun i => sizesFor 2 2 (q i).1.1)
      (fun i => padBill (q i)) := by
    refine p.paid _ C ?_
    intro i
    push_cast
    exact mul_le_mul_of_nonneg_left (pad_floor _) (by positivity)
  exact Paid.input.fst.fst.seq e.fst.fst

theorem paid_pad (q : ι → Delayed.Task F) (s : ∀ i, 0 < (q i).1.1)
    (p : ∀ i, 0 < (q i).1.2.1) :
    Paid F (fun i => tailData (q i)) (fun i => allChanges (q i))
      (fun i => padBill (q i)) := by
  let m := fun i => (2:ℕ)^Nat.clog 2 (q i).1.1
  have b : Budget (fun i => padBill (q i)) :=
    fun _ => (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (pad_floor _)
  refine Paid.tabulate (n:=m) (U:=fun i => ((q i).1.2.1:ℝ)) (f:=fun i => fill (q i))
    (base:=fun _ => (0,fun _ => 0)) b (Budget.of_nat p) 2 ?_ (paid_sizing q)
    (((Fixed.num 0).pair (Fixed.lit 0).empty).paid _ b)
    (paid_fill (fun j : Tick m => q j.1) (fun j => j.2.val) (fun j => p j.1))
  intro i
  have a : (m i:ℝ) ≤ (2:ℕ) * ((q i).1.1:ℝ) := by
    exact_mod_cast pad_side (by decide : 1 < 2) (s i)
  refine (mul_le_mul_of_nonneg_right a (Nat.cast_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (panel_floor _) (by positivity)

theorem paid_padded (q : ι → Delayed.Task F) (s : ∀ i, 0 < (q i).1.1)
    (p : ∀ i, 0 < (q i).1.2.1) :
    Paid F (fun i => tailData (q i)) (fun i => (Delayed.solve (q i)).1.1)
      (fun i => padBill (q i)) := by
  have b : Budget (fun i => padBill (q i)) :=
    fun _ => (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (pad_floor _)
  have w := Fixed.var (F:=F) (X:=ℕ × Mem (Change F))
  exact ((Paid.input.fst.fst.pair (paid_pad q s p)).thenFixed
    ((w.fst.eq (.num 1)).by_test (w.snd.get (.num 0)).empty w.snd) b).congr
    (fun i => by simp only [exact_padding (q i) (s i)])

/-! Construct all indexed branch lists and the terminal guide state. -/
theorem pad_overhead {q : Delayed.Task F} (g : Scoped w q d) : padBill q = w.overhead := by
  rw [padBill,g.slots,g.width,Grove.overhead]

theorem paid_data_source (q : ι → Delayed.Task F) :
    Paid F q (fun i => Delayed.data (q i)) (fun i => padBill (q i)) := by
  have b : Budget (fun i => padBill (q i)) :=
    fun _ => (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (pad_floor _)
  have v := Fixed.var (F:=F) (X:=Delayed.Task F)
  have a := Fixed.var (F:=F) (X:=(Delayed.Task F × ℕ) × ℕ)
  exact v.fst.fst.payRect v.fst.snd.fst
    ((a.fst.fst.snd.snd.get a.fst.snd).get a.snd) q b
    (fun i => ⟨(le_add_of_nonneg_right zero_le_one).trans (pad_floor _),
      width_floor _,panel_floor _⟩)

theorem paid_kit (w : ι → Grove) (q : ι → Delayed.Task F)
    (d : ι → ℕ) (g : ∀ i, Scoped (w i) (q i) (d i)) :
    Paid F (fun i => (w i,q i)) (fun i => kit (w i) (q i))
      (fun i => (w i).overhead) := by
  have u := Paid.input (F:=F) (a:=fun i => (w i,q i)) (T:=fun i => (w i).overhead)
  have r := u.snd.seq ((paid_data_source q).mono (fun i => (pad_overhead (g i)).le))
  exact u.fst.pair ((u.fst.seq (listed _)).pair (u.snd.fst.pair (u.snd.snd.fst.pair r)))

theorem paid_end (w : ι → Grove) (q : ι → Delayed.Task F)
    (d : ι → ℕ) (g : ∀ i, Scoped (w i) (q i) (d i))
    (p : ∀ i, 0 < (q i).1.2.1) :
    Paid F (fun i => (w i,q i)) (fun i => tailData (q i))
      (fun i => effort (w i) (d i)) := by
  have a := ((paid_kit w q d g).mono (fun i => effort_min (w i) (d i))).seq
    (paid_chain w q d g p)
  exact Paid.input.snd.fst.pair (a.congr
    (f:=fun i => state (q i) (q i).1.1) (fun i => by rw [(g i).slots]))

end

/-! A sparse replacement run writes exactly the same log and charges. -/
section
open Adaptive Postorder
variable {s : ℝ}

theorem paid_receipt (w : ι → Grove) (q : ι → Delayed.Task F) (d : ι → ℕ)
    (g : ∀ i, Scoped (w i) (q i) (d i))
    (pos : ∀ i, 0 < (q i).1.1) (p : ∀ i, 0 < (q i).1.2.1) :
    Paid F (fun i => (w i,q i))
      (fun i => (Delayed.written (q i),(Delayed.solve (q i)).2.1))
      (fun i => effort (w i) (d i)) := by
  have r (i) : padBill (q i) ≤ effort (w i) (d i) :=
    (pad_overhead (g i)).le.trans (effort_min ..)
  have y := paid_end w q d g p
  have a := y.seq ((paid_padded q pos p).mono r)
  have z := (Paid.input.snd.pair a).seq ((Delayed.paid_book _ pos p).mono
    (fun i => (panel_floor (q i)).trans (r i)))
  exact z.pair (y.snd.snd.fst.congr
    (fun i => congrArg Prod.fst (Delayed.success (q i)).2.symm))

structure Trusted (x : Postorder.Pass F) (d : ℕ) : Prop where
  ground : Grounded x.1 d
  valid : 0 < x.1.count → Scoped x.1.shape (x.1.together x.2) d

theorem paid_positive (P : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 < s)
    (q : ι → Postorder.Pass F) (d : ι → ℕ)
    (good : ∀ i, Trusted (q i) (d i)) (a : ∀ i, 0 < (q i).1.count) :
    Paid F q (fun i => (Delayed.written ((q i).1.together (q i).2),
      (Delayed.solve ((q i).1.together (q i).2)).2.1))
      (fun i => charge s (q i).1 (d i)) := by
  have u := paid_task P hs q d a (fun i => (good i).ground)
  have v := (Paid.input (a:=q)).fst.seq ((Job.paid_shape (fun i => (q i).1)).mono
    (fun i => slot_room s (q i).1 (d i)))
  exact (v.pair u).seq ((paid_receipt (fun i => (q i).1.shape)
    (fun i => (q i).1.together (q i).2) d (fun i => (good i).valid (a i)) a
    (fun i => Job.positive (good i).ground.sound (a i))).mono (fun i => effort_le ..))

/-! Include the empty case in the paid compressed pass. -/
theorem paid_collect (P : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 < s)
    (q : ι → Postorder.Pass F) (d : ι → ℕ) (good : ∀ i, Trusted (q i) (d i)) :
    Paid F q (fun i => (q i).1.collect (q i).2)
      (fun i => charge s (q i).1 (d i)) := by
  let z := fun i => (q i).1
  have v := Fixed.var (F:=F) (X:=Postorder.Pass F)
  have b := (Job.enough z).grow (fun i => slot_room s (z i) (d i))
  let t := fun i => decide ((z i).count = 0)
  have h : Paid F q t (fun i => charge s (z i) (d i)) :=
    (v.fst.fst.fst.eq (.num 0)).paid q b
  let D := {i // t i = false}
  let x := fun i : D => q i
  have a (i : D) : 0 < (x i).1.count :=
    Nat.pos_of_ne_zero (of_decide_eq_false i.property)
  have y := Job.paid_empty (fun i : {i // t i = true} => q i)
  have f := paid_positive P hs x (fun i => d i) (fun i => good i) a
  exact (Paid.choose (b:=fun i => (z i).emptyReceipt)
    (d:=fun i => (Delayed.written ((z i).together (q i).2),
      (Delayed.solve ((z i).together (q i).2)).2.1)) b h
    (y.mono (fun i => slot_room s (z i) (d i))) f).congr
    (fun i => by simp only [t,z,decide_eq_true_eq,Job.collect])

end

end NR53.Replace.Partial
