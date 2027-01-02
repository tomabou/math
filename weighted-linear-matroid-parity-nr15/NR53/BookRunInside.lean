import NR53.BookRunRates
import NR53.BookRunAddress
import NR53.DelayTolls
import NR53.DelayInside
import NR53.Magnitude

/-! Per-element program for the selector stored in a junction page. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Restitch.Slim
open Finset Front Phys Postorder.Split Contacts.Remap Refill Refill.Fast Packing Recovery
variable {F : Type} [Field F] [DecidableEq F] {i j k a b m n o t h r p : ℕ}
  {x : Refill.File F} {v : Ranges} {tip : Mem ℕ} {ι : Type*} {T : ι → ℝ}

theorem fix_linkValue {X : Type} {j₀ a₀ s k₀ : X → ℕ} {t₀ : X → Selector}
    (j : Fixed F j₀) (a : Fixed F a₀) (m : Fixed F s) (k : Fixed F k₀) (t : Fixed F t₀) :
    Fixed F (fun i => linkValue (j₀ i) (a₀ i) (s i) (k₀ i) (t₀ i)) := by
  refine (((k.eq (.num 0)).either (a.eq j).neg).branch (k.pair m) t).congr ?_
  intro i
  simp [linkValue]

theorem pay_select (a : ι → CellQuery F)
    (l : ∀ i, (recordAt (a i).1).size ≤ (a i).1.1.1.file.count) :
    Paid F a (fun i => selectAt (a i).1.1 (a i).1.2.1 (a i).1.2.2 (a i).2)
      (fun i => rate (a i).1.1.1.fast) := by
  have b : Budget (fun i => rate (a i).1.1.1.fast) := fun _ => rate_pos _
  have w := (fix_request.paid a b).seq ((pay_parent _).mono (fun _ => rate_le _))
  have u := Paid.input (F:=F) (a:=a) (T:=fun i => rate (a i).1.1.1.fast)
  have d := u.fst.seq ((pay_latest _).snd.fst.mono (fun _ => rate_le _))
  have v := Fixed.var (F:=F) (X:=CellQuery F × ℕ × ℕ × Selector)
  have z := v.fst.fst.fst.fst.fst.fst.fst.fst.fst
  have i := v.fst.snd
  have o := v.fst.fst.snd.fst
  have j := v.fst.fst.snd.snd
  have t := (i.lt (fix_size z)).both ((fix_center z o i).eq j)
  have f := fix_linkValue j v.snd.fst (fix_loc z o j) v.snd.snd.fst v.snd.snd.snd
  exact (u.pair (w.pair (d.pair (pay_entry a l)))).thenFixed
    (t.branch f ((Fixed.num 0).pair (Fixed.num 0))) b

theorem Accurate.size_le {z : Library F} (g : Accurate z p tip) (h : o ≤ z.1.file.count)
    (e : i < z.1.file.width) : (recordAt (z,o,i)).size ≤ z.1.file.count :=
  (congrArg Slot.depth (g.slots _ h _ e)).trans_le ((depth_le _ _ _ e).trans h)

/-! The lookup address and both branch conditions are computed by fixed index arithmetic. -/
abbrev Ask (F : Type) := Index F × ℕ
def indexFile (a : Ask F) := a.1.1.1.file
def headTest (a : Ask F) := firstAt (indexFile a) a.2
def usedTest (a : Ask F) := existsAt (indexFile a) a.2
def refer (a : Ask F) : Inspect F × Grid ℕ :=
  ((a.1.1,turn (indexFile a) a.2,axisAt (indexFile a) a.2),a.1.2)
def lookupTime (a : Ask F) := tariff a.1.1.1.fast

theorem fix_file : Fixed F (indexFile (F:=F)) :=
  (Fixed.var (F:=F) (X:=Ask F)).fst.fst.fst.fst.fst.fst.fst.fst

theorem fix_usedTest : Fixed F (usedTest (F:=F)) := by
  have y := Fixed.var (F:=F) (X:=Ask F)
  have v := fix_file (F:=F)
  have l := (Fixed.num 1).inc ((fix_records v).times ((Fixed.num 2).times (fix_size v)))
  exact ((Fixed.num 0).lt y.snd).both (y.snd.lt l)

theorem fix_refer : Fixed F (refer (F:=F)) := by
  have y := Fixed.var (F:=F) (X:=Ask F)
  have t := (y.snd.dec (.num 1)).quot (.num 2)
  have n := fix_size (fix_file (F:=F))
  exact (y.fst.fst.pair ((t.quot n).pair (t.rem n))).pair y.fst.snd

theorem fix_headTest : Fixed F (headTest (F:=F)) := by
  have y := Fixed.var (F:=F) (X:=Ask F)
  have z := fix_refer (F:=F)
  exact y.snd.eq (fix_loc fix_file z.fst.snd.fst z.fst.snd.snd)

theorem fix_blank : Fixed F (fun a : Ask F => zeroBook F a.2) := by
  have u := Fixed.num (F:=F) (X:=Ask F) 0
  exact (u.pair (u.pair u).empty).seq fixed_junction

/-! Include both price lookups, the field division and the test for the pivot itself. -/
def ofPeak (y : Inspect F) : Inspect F := (y.1,y.2.1,peak y.1.1.file y.2.1)

theorem fixed_ofPeak : Fixed F (ofPeak (F:=F)) := by
  have y := Fixed.var (F:=F) (X:=Inspect F)
  exact y.fst.pair (y.snd.fst.pair (fixed_peak y.fst.fst.fst.fst.fst.fst.fst y.snd.fst))

theorem pay_weight (a : ι → Inspect F) :
    Paid F a (fun i => weightAt (a i).1 (a i).2.1 (a i).2.2)
      (fun i => Fast.price (a i).1.1.fast) := by
  have b : Budget (fun i => Fast.price (a i).1.1.fast) := fun _ => price_pos _
  have w := (fixed_ofPeak.paid a b).seq (pay_view _).fst.snd
  have u := pay_view a
  have y := Fixed.var (F:=F) (X:=Inspect F × ℤ × ℤ)
  have t := y.fst.fst.fst.fst.fst.fst.fst.fst
  have c := (t.fst.fst.snd.snd.snd.snd.get y.fst.snd.fst).get y.fst.snd.snd
  exact (Paid.input.pair (w.pair u.fst.snd)).thenFixed
    ((y.snd.fst.sameInt y.snd.snd).by_test c (.lit 0)) b

theorem pay_coeff (a : ι → Inspect F) :
    Paid F a (fun i => coeffAt (a i).1 (a i).2.1 (a i).2.2)
      (fun i => Fast.price (a i).1.1.fast) := by
  have b : Budget (fun i => Fast.price (a i).1.1.fast) := fun _ => price_pos _
  have w := (fixed_ofPeak.paid a b).seq (pay_weight _)
  have y := Fixed.var (F:=F) (X:=Inspect F × F × F)
  have t := y.fst.fst.fst.fst.fst.fst.fst.fst
  have i := y.fst.snd.snd
  have u := (i.eq (fixed_peak t y.fst.snd.fst)).by_test (.lit 1) (y.snd.fst.div y.snd.snd)
  exact (Paid.input.pair ((pay_weight a).pair w)).thenFixed
    ((i.lt (fix_size t)).by_test u (.lit 0)) b

/-! Read recipes for each subordinate array. They are proved correct for every natural index. -/
def emptyRef (_i : ι) : Mem Unit := fun _ => ()
def budget (x : Inspect F) := tariff x.1.1.fast
theorem budget_pos (x : Inspect F) : 1 ≤ budget x := tariff_pos _
theorem fee_le (x : Inspect F) : Fast.price x.1.1.fast ≤ (budget x:ℝ) := by
  rw [budget,tariff_eq];exact rate_le _

theorem make_cards (a : ι → Inspect F) :
    Makes F emptyRef a (fun i => cardAt (a i).1 (a i).2.1 (a i).2.2) (fun i => budget (a i)) := by
  apply Makes.array (fun _ => budget_pos _)
  exact ((pay_card (fun j : ι × ℕ => (a j.1,j.2))).mono
    (fun j => fee_le (a j.1))).makes _

theorem make_links (a : ι → Inspect F) :
    Makes F emptyRef a (fun i => linkAt (a i).1 (a i).2.1 (a i).2.2) (fun i => budget (a i)) := by
  apply Makes.array (fun _ => budget_pos _)
  exact ((pay_link (fun j : ι × ℕ => (a j.1,j.2))).mono
    (fun j => fee_le (a j.1))).makes _

theorem make_row (a : ι → Inspect F) :
    Makes F emptyRef a (fun i => coeffAt (a i).1 (a i).2.1) (fun i => budget (a i)) := by
  let z := fun j : ι × ℕ => (a j.1,j.2)
  have b : Budget (fun j : ι × ℕ => (budget (a j.1):ℝ)) :=
    fun j => (price_pos _).trans (fee_le (a j.1))
  have p := (fix_request.paid z b).seq ((pay_coeff _).mono (fun j => fee_le (a j.1)))
  exact Makes.array (fun _ => budget_pos _) (p.makes _)

theorem make_select (a : ι → Inspect F)
    (l : ∀ i, (recordAt (a i)).size ≤ (a i).1.1.file.count) :
    Makes F emptyRef a (fun i => selectAt (a i).1 (a i).2.1 (a i).2.2) (fun i => budget (a i)) := by
  apply Makes.array (fun _ => budget_pos _)
  exact ((pay_select (fun j : ι × ℕ => (a j.1,j.2)) (fun j => l j.1)).mono
    (fun j => (tariff_eq (a j.1).1.1.fast).ge)).makes _

theorem make_node (a : ι → Inspect F)
    (l : ∀ i, (recordAt (a i)).size ≤ (a i).1.1.file.count) :
    Makes F emptyRef a (fun i => node (a i).1 (a i).2.1 (a i).2.2) (fun i => budget (a i)) := by
  have z := Fixed.var (F:=F) (X:=Inspect F)
  have u := (Fixed.num (F:=F) (X:=Inspect F) 0)
  have n := fix_size z.fst.fst.fst.fst.fst.fst.fst
  have s := (n.pair (u.pair u).empty).seq (fixed_junction (F:=F))
  have h : ∀ i, 1 ≤ budget (a i) := fun _ => budget_pos _
  exact (Makes.fixed s.fst a emptyRef h).pair ((Makes.fixed s.snd.fst a emptyRef h).pair
    ((Makes.fixed s.snd.snd.fst a emptyRef h).pair ((Makes.fixed s.snd.snd.snd.fst a emptyRef h).pair
      ((make_select a l).pair (Makes.fixed s.snd.snd.snd.snd.snd a emptyRef h)))))

/-! The generated pivot page uses a single store on the saved matrix handle. Auxiliary rows, cards and pointers are independent read recipes. -/
abbrev Issue (F : Type) := Inspect F × Grid ℕ
def issue (a : Issue F) := publish a.1.1 a.2 a.1.2.1 a.1.2.2

set_option maxHeartbeats 1250000 in
theorem make_publish (a : ι → Issue F) :
    Makes F emptyRef a (fun i => issue (a i)) (fun i => budget (a i).1) := by
  let t := fun i => budget (a i).1
  have h : ∀ i, 1 ≤ t i := fun _ => budget_pos _
  have b : Budget (fun i => (t i:ℝ)) := fun i => (price_pos _).trans (fee_le _)
  have v := Fixed.var (F:=F) (X:=Issue F)
  have m := v.fst.fst.fst.fst.fst.fst.fst.fst
  have n := fix_size m
  have o := v.fst.snd.fst
  have j := v.fst.snd.snd
  have f := (v.snd.get o).get j
  have k := (f.eq (.num 0)).by_test n (f.dec (.num 1))
  have r := m.fst.snd.get o
  have s := Fixed.num (F:=F) (X:=Issue F) 0
  have d := Fixed.bit (F:=F) (X:=Issue F) false
  have l := v.fst.paid a b
  have c := l.feed (make_cards _)
  have u := l.feed (make_links _)
  have w := l.feed (make_row _)
  have g := (Makes.fixed r a emptyRef h).store (n.paid a b) w h
  have h₁ := Makes.fixed (n.pair (j.pair d)) a emptyRef h
  have h₂ := Makes.fixed (k.pair s) a emptyRef h
  have h₃ := Makes.fixed (s.pair s) a emptyRef h
  have h₄ := Makes.fixed (s.pair (s.pair s)) a emptyRef h
  have h₅ := Makes.fixed ((s.pair (d.pair s)).empty.pair (s.empty.pair (d.pair s).empty)) a emptyRef h
  have H := h₂.pair (h₃.pair (h₄.pair (g.pair h₅)))
  have y := Makes.fixed (s.empty.pair s.empty) a emptyRef h
  have z := (Makes.fixed s a emptyRef h).pair c
  have t₀ := Makes.fixed (s.pair s).empty a emptyRef h
  exact h₁.pair (H.pair (y.pair (z.pair (t₀.pair u))))

theorem make_join (a : ι → Issue F)
    (l : ∀ i, (recordAt (a i).1).size ≤ (a i).1.1.1.file.count) :
    Makes F emptyRef a (fun i => node (a i).1.1 (a i).1.2.1 (a i).1.2.2)
      (fun i => budget (a i).1) := by
  have v := Fixed.var (F:=F) (X:=Issue F)
  exact (v.fst.paid a (fun i => (price_pos _).trans (fee_le (a i).1))).feed (make_node _ l)

/-! Uniform generation of the legacy book, valid for every address and every subarray read, without passing the proof or a location witness to the program. -/
def suitable (a : Ask F) := ∃ p tip, Accurate a.1.1 p tip
def payload (a : Ask F) :=
  if headTest a then issue (refer a)
  else node (refer a).1.1 (refer a).1.2.1 (refer a).1.2.2

theorem make_payload (a : ι → Ask F) (v : ∀ i, suitable (a i))
    (u : ∀ i, usedTest (a i) = true) :
    Makes F emptyRef a (fun i => payload (a i)) (fun i => lookupTime (a i)) := by
  let r := fun i => refer (a i)
  have l (i) : (recordAt (r i).1).size ≤ (r i).1.1.1.file.count := by
    obtain ⟨p,t,h⟩ := v i
    obtain ⟨m,n,_⟩ := address (x:=indexFile (a i)) (u i)
    exact h.size_le m.le n
  have b : Budget (fun i => (lookupTime (a i):ℝ)) := fun i =>
    (price_pos _).trans (fee_le (r i).1)
  have d := fix_refer.paid a b
  exact Makes.branch (fun _ => tariff_pos _) (fix_headTest.paid a b)
    (d.feed (make_publish r)) (d.feed (make_join r l))

theorem make_shelve (a : ι → Ask F) (v : ∀ i, suitable (a i)) :
    Makes F emptyRef a (fun i => shelve (a i).1 (a i).2) (fun i => lookupTime (a i)) := by
  have b : Budget (fun i => (lookupTime (a i):ℝ)) := fun i =>
    (price_pos _).trans (fee_le (refer (a i)).1)
  exact Makes.choose (t:=fun i => usedTest (a i)) (b:=fun i => payload (a i))
    (d:=fun i => zeroBook F (a i).2) (fun _ => tariff_pos _) (fix_usedTest.paid a b)
    (make_payload _ (fun i => v i.val) (fun i => i.property))
    ((fix_blank.paid a b).makes emptyRef |>.pull Subtype.val)

theorem make_book (a : ι → Start F) (v : ∀ i, Fits (a i)) :
    Makes F emptyRef (fun j : ι × ℕ => (indexed (a j.1),j.2))
      (fun j => (rebuild (a j.1).1.1.1.1 (a j.1).2.1 (a j.1).2.2).2.2 j.2)
      (fun j => tariff (a j.1).1) := by
  have t := make_shelve (fun j : ι × ℕ => (indexed (a j.1),j.2))
    (fun j => ⟨_,_,(v j.1).accurate⟩)
  exact t.congr (fun j => congrFun (v j.1).accurate.book j.2)

/-! Compute the reserve for the page reader by actual integer halving. The cost fits in the preparation budget. -/
theorem log_room (q : Cache F) :
    (tariff q:ℝ) ≤ bookCost q := by
  apply le_trans _ (book_room q)
  have g := step_size q
  have h := Fast.visit_pos q.1.1.1
  have a := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (q.1.1.2.1.1:ℝ)+1)
  have b := mul_le_mul_of_nonneg_left g.2.2 (Nat.cast_nonneg (α:=ℝ) q.1.1.1.count)
  unfold tariff charge
  rw [Nat.cast_add]
  have d : (logFactor q.1.1.2.1.1:ℝ) ≤ stepTime q := g.1
  have e : (logFactor q.1.1.1.count:ℝ) ≤ q.1.1.1.count+1 := by
    have r : logFactor q.1.1.1.count < q.1.1.1.count+2 := Nat.log_lt_self _ (by omega)
    exact_mod_cast Nat.le_of_lt_succ r
  linarith [Nat.cast_nonneg (α:=ℝ) q.1.1.2.1.1]

theorem pay_tariff (a : ι → Cache F) (e : ∀ i, (tariff (a i):ℝ) ≤ T i) :
    Paid F a (fun i => tariff (a i)) T := by
  have b : Budget T := fun i => (show 1 ≤ (tariff (a i):ℝ) by exact_mod_cast tariff_pos _).trans (e i)
  have y := Fixed.var (F:=F) (X:=Cache F)
  have f := (y.fst.fst.snd.fst.fst.asInt.paid a b).seq
    (paid_log F (fun i => (a i).1.1.2.1.1) b (fun i =>
      (Nat.cast_le.mpr (Nat.le_add_right _ _)).trans (e i)))
  have t := ((fix_records y.fst.fst.fst).asInt.paid a b).seq
    (paid_log F (fun i => (a i).1.1.1.count) b (fun i =>
      (Nat.cast_le.mpr (Nat.le_add_left _ _)).trans (e i)))
  have w := Fixed.var (F:=F) (X:=ℕ × ℕ)
  exact (f.pair t).thenFixed (w.fst.inc w.snd) b

/-! Read the rebuilt book locally, charging the reader and copying its result. -/
section
variable {X Y : Type} {t : ι → Y} {n : ι → ℕ}

theorem with_book (s : Scope.Seal F Y) (a : ι → X) (d : ι → Start F)
    (v : ∀ i, Fits (d i)) (h : ∀ i, bookCost (d i).1 ≤ T i) (nx : ∀ i, (n i:ℝ)+1 ≤ T i)
    (src : Paid F a d T) (width : Paid F a n T)
    (l : Paid F (fun i => ((a i,indexed (d i)),(rebuild (d i).1.1.1.1 (d i).2.1 (d i).2.2).2.2)) t T)
    (Q : ι → ℕ) : Paced F a (fun i => s.copy (n i) (t i)) (fun i => T i*(1+tariff (d i).1)) Q := by
  let z := fun i => (a i,indexed (d i))
  have e : Paid F a z T := Paid.input.pair (src.seq ((pay_indexed d (fun i => (v i).count)).mono h))
  have b : Budget T := fun i => (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (nx i)
  have u : Paid F z (fun i => tariff (d i).1) T := by
    have g := Paid.input (a:=z) (F:=F) (T:=T)
    exact g.snd.fst.fst.fst.fst.seq (pay_tariff (fun i => (d i).1) (fun i => (log_room _).trans (h i)))
  let w := fun j : ι × ℕ => (z j.1,j.2)
  have w' := Paid.input (a:=w) (F:=F) (T:=fun j => (tariff (d j.1).1:ℝ))
  have q := (w'.fst.snd.pair w'.snd).feed (make_book d v)
  refine ((e.mono (fun i => le_mul_of_one_le_right (zero_le_one.trans (b i)) (by simp))).paced Q).seq ?_
  exact Paced.inside s z nx (((Paid.input (a:=z) (F:=F) (T:=T)).fst.seq width).pair u) q l Q

end

end NR53.Branched.Restitch.Slim
