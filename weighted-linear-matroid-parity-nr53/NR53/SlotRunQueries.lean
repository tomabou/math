import NR53.SlotRunFixed

/-! Allocate one scan of the axes per run and one scan of the rows per record. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Restitch.Slim
open Finset Front Phys Postorder.Split Contacts.Remap Refill Refill.Fast Packing Recovery
variable {F : Type} [Field F] [DecidableEq F] {i j k a b m n o t h r p : ℕ}
  {x : Refill.File F} {v : Ranges} {tip : Mem ℕ} {ι : Type*} {T : ι → ℝ}

def stepTime (q : Cache F) := Fast.price q + q.1.1.1.rows
def charge (q : Cache F) := ((q.1.1.2.1.1:ℝ)+1)*Fast.visit q.1.1.1 +
  ((q.1.1.1.count:ℝ)+1)*stepTime q

theorem step_size (q : Cache F) :
    Fast.price q ≤ stepTime q ∧ (q.1.1.1.rows:ℝ) ≤ stepTime q ∧ 1 ≤ stepTime q := by
  have r := price_pos q
  exact ⟨le_add_of_nonneg_right (by positivity),le_add_of_nonneg_left (by linarith),
    r.trans (le_add_of_nonneg_right (by positivity))⟩

theorem space (q : Cache F) :
    Fast.visit q.1.1.1 ≤ charge q ∧ (q.1.1.2.1.1:ℝ)*Fast.visit q.1.1.1 ≤ charge q ∧
    (q.1.1.1.count:ℝ)*stepTime q ≤ charge q ∧ 1 ≤ charge q := by
  have g := Fast.visit_pos q.1.1.1
  have d := (step_size q).2.2
  have b := mul_nonneg (Nat.cast_nonneg (α:=ℝ) q.1.1.2.1.1) (zero_le_one.trans g)
  have c := mul_nonneg (Nat.cast_nonneg (α:=ℝ) q.1.1.1.count) (zero_le_one.trans d)
  unfold charge;constructor
  · linarith
  exact ⟨by linarith,by linarith,by linarith⟩

theorem pay_conflict (a : ι → Cache F × ℕ) :
    Paid F a (fun i => conflict (a i).1 (a i).2) (fun i => Fast.visit (a i).1.1.1.1) := by
  have y := Fixed.var (F:=F) (X:=(Cache F × ℕ) × ℕ)
  have v := Fixed.var (F:=F) (X:=Cache F × ℕ)
  have r := y.fst.fst
  have o := (r.fst.fst.snd.snd.fst.get y.fst.snd).get y.snd
  exact (fix_size v.fst.fst.fst.fst).bucket o (fix_differs r y.fst.snd o y.snd) a
    (fun _ => Fast.visit_pos _) (fun _ => le_add_of_nonneg_right zero_le_one)

theorem pay_conflicts (a : ι → Cache F) :
    Paid F a (fun i => conflicts (a i)) (fun i => charge (a i)) := by
  let n := fun i => (a i).1.1.2.1.1
  have b : Budget (fun i => charge (a i)) := fun i => (space _).2.2.2
  have z := Fixed.var (F:=F) (X:=Cache F)
  exact Paid.tabulate (n:=n) (U:=fun i => Fast.visit (a i).1.1.1) (base:=fun _ _ => 0)
    (f:=fun i k => conflict (a i) k) b (fun _ => Fast.visit_pos _) 1
    (fun i => by rw [Nat.cast_one,one_mul];exact (space _).2.1)
    (z.fst.fst.snd.fst.fst.paid a b) ((Fixed.num 0).empty.paid a b)
    (pay_conflict (fun j : Tick n => (a j.1,j.2.val)))

theorem pay_numbers (a : ι → Cache F × ℕ) :
    Paid F a (fun i => numbers (a i).1 (a i).2) (fun i => stepTime (a i).1) := by
  have b : Budget (fun i => stepTime (a i).1) := fun _ => (step_size _).2.2
  have z := (pay_zone a).mono (fun i => (step_size _).1)
  let r := fun i => (a i,Fast.zone (a i).1.1.1.2.1 (a i).2)
  have g : Paid F a r (fun i => stepTime (a i).1) := Paid.input.pair z
  have y := Fixed.var (F:=F) (X:=((Cache F × ℕ) × ℕ) × ℕ)
  have w := Fixed.var (F:=F) (X:=(Cache F × ℕ) × ℕ)
  have m := w.fst.fst.fst.fst.fst.fst.fst.fst
  have t := y.fst.fst.fst
  have u := fix_lens t y.fst.fst.snd y.fst.snd y.snd
  have l := fix_center t.fst.fst.fst y.fst.fst.snd y.snd
  exact g.seq ((m.preimages u r b (fun _ => (step_size _).2.1)).pair
    (m.preimages l r b (fun _ => (step_size _).2.1)))

/-! Read the bit at a record using the precomputed bucket directory. -/
abbrev Marked (F : Type) := Cache F × Grid ℕ

theorem pay_bit (w : ι → Marked F × ℕ) :
    Paid F w (fun i => hasMix (w i).1.1 (w i).1.2 (w i).2)
      (fun i => stepTime (w i).1.1) := by
  let b : Budget (fun i => stepTime (w i).1.1) := fun _ => (step_size _).2.2
  have z := Paid.input (F:=F) (a:=w) (T:=fun i => stepTime (w i).1.1)
  have r := (z.fst.fst.pair z.snd).seq
    ((pay_zone (fun i => ((w i).1.1,(w i).2))).mono (fun i => (step_size (w i).1.1).1))
  have e := Fixed.var (F:=F) (X:=(Marked F × ℕ) × ℕ)
  exact (z.pair r).thenFixed ((((e.fst.fst.snd.get e.snd).get e.fst.snd).eq (.num 0)).neg) b

theorem pay_marks (z : ι → Marked F) :
    Paid F z (fun i => tab false (z i).1.1.1.1.count (hasMix (z i).1 (z i).2))
      (fun i => charge (z i).1) := by
  let n := fun i => (z i).1.1.1.1.count
  have b : Budget (fun i => charge (z i).1) := fun i => (space _).2.2.2
  have h : Budget (fun i => stepTime (z i).1) := fun _ => (step_size _).2.2
  have f := Fixed.var (F:=F) (X:=Marked F)
  exact Paid.tabulate (n:=n) (base:=fun _ => false)
    (f:=fun i o => hasMix (z i).1 (z i).2 o) b h 1
    (fun i => by rw [Nat.cast_one,one_mul];exact (space _).2.2.1)
    ((fix_records f.fst.fst.fst.fst).paid z b) ((Fixed.bit false).paid z b)
    (pay_bit (fun j : Tick n => (z j.1,j.2.val)))

/-! Materialize all row counts and conflict bits, with the logarithmic cost of finding the enclosing run. -/
theorem pay_bits (a : ι → Cache F) :
    Paid F a (fun i => bits (a i)) (fun i => charge (a i)) := by
  have d : Paid F a (fun i => (a i,conflicts (a i))) (fun i => charge (a i)) :=
    Paid.input.pair (pay_conflicts a)
  exact d.seq (pay_marks (fun i => (a i,conflicts (a i))))

theorem pay_reports (a : ι → Cache F) :
    Paid F a (fun i => reports (a i)) (fun i => charge (a i)) := by
  let n := fun i => (a i).1.1.1.count
  have b : Budget (fun i => charge (a i)) := fun i => (space _).2.2.2
  have h : Budget (fun i => stepTime (a i)) := fun _ => (step_size _).2.2
  have f := Fixed.var (F:=F) (X:=Cache F)
  have z := ((Fixed.num (X:=Cache F) (F:=F) 0).pair (Fixed.num 0).empty).empty
  exact (Paid.tabulate (n:=n) (base:=fun _ => blankCounts) (f:=fun i => numbers (a i)) b h 1
    (fun i => by rw [Nat.cast_one,one_mul];exact (space _).2.2.1)
    ((fix_records f.fst.fst.fst).paid a b) ((z.pair z).paid a b)
    (pay_numbers (fun j : Tick n => (a j.1,j.2.val)))).pair (pay_bits a)

abbrev Start (F : Type) := Cache F × ℕ × Mem ℕ

theorem pay_plan (a : ι → Start F) (l : ∀ i, (a i).2.1 ≤ (a i).1.1.1.1.width) :
    Paid F a (fun i => compact (a i).1 (a i).2.1 (a i).2.2) (fun i => charge (a i).1) := by
  have z := Fixed.var (F:=F) (X:=Start F × ℕ)
  have f := Fixed.var (F:=F) (X:=Start F)
  have b : Budget (fun i => charge (a i).1) := fun i => (space _).2.2.2
  have u := Paid.input (F:=F) (a:=a) (T:=fun i => charge (a i).1)
  have t := f.snd.fst.bucket (z.fst.fst.fst.fst.fst.snd.get (z.fst.snd.snd.get z.snd)) (.bit true)
    a b (fun i => (Nat.cast_le.mpr (l i)).trans ((le_add_of_nonneg_right zero_le_one).trans
      (space (a i).1).1))
  exact (u.fst.pair (u.fst.seq (pay_reports _))).pair (t.pair u.snd.snd)

/-! Fixed-size programs for slot headers, append operations and recorded comparison results. -/
section
variable {X : Type} {u : X → Token} {y : X → Plan F} {s i₀ j₀ o₀ : X → ℕ}
  {b₀ a₀ : X → Bool} {r₀ : X → Pointer}

theorem fix_first (g : Fixed F r₀) : Fixed F (fun z => Token.first (r₀ z)) :=
  (g.pair g).pair ((Fixed.num 0).pair (Fixed.num 0).empty)

theorem fix_initial (e : Fixed F y) (i : Fixed F i₀) :
    Fixed F (fun z => (y z).initial (i₀ z)) := by
  have j := (e.snd.fst.get i).dec (.num 1)
  exact fix_first ((Fixed.bit false).pair (j.pair (e.snd.snd.get j)))

theorem fix_grow (g : Fixed F u) (a : Fixed F s) (o : Fixed F o₀) :
    Fixed F (fun z => (u z).grow (s z) (o₀ z)) :=
  (g.fst.fst.pair ((Fixed.bit true).pair (a.pair (.num 1)))).pair
    ((g.snd.fst.inc (.num 1)).pair (g.snd.snd.put g.snd.fst o))

theorem fix_act (g : Fixed F u) (a : Fixed F i₀) (b : Fixed F j₀) (o : Fixed F o₀)
    (t : Fixed F s) (h : Fixed F b₀) (m : Fixed F a₀) :
    Fixed F (fun z => actToken (u z) (i₀ z) (j₀ z) (o₀ z) (s z) (b₀ z) (a₀ z)) := by
  have f := g.fst.snd
  have v := fix_first ((Fixed.bit false).pair (f.snd.fst.pair ((a.eq b).by_test f.snd.snd a)))
  have r := fix_first ((Fixed.bit true).pair (t.pair (.num 0)))
  exact (f.fst.either m).branch ((((a.eq b).both f.fst).both h).branch
    (m.branch (fix_grow g (t.inc (.num 1)) o) g) r) v

theorem fix_mix (e : Fixed F y) (o : Fixed F o₀) (i : Fixed F i₀) :
    Fixed F (fun z => (y z).mix (o₀ z) (i₀ z)) :=
  (i.eq (fixed_peak e.fst.fst.fst.fst.fst o)).both (e.fst.snd.snd.get o)

theorem fix_same (e : Fixed F y) (o : Fixed F o₀) (i : Fixed F i₀) :
    Fixed F (fun z => (y z).same (o₀ z) (i₀ z)) := by
  have r := e.fst.snd.fst.get o
  exact (r.fst.get i).fst.eq (r.snd.get i).fst

theorem fix_log : Fixed F (fun _ : X => fun _ : ℕ => Token.first vacantPointer) :=
  (fix_first ((Fixed.bit false).pair ((Fixed.num 0).pair (Fixed.num 0)))).empty

end

/-! Charge both predecessor lookups when decoding a nonpivot slot, including every prefix query. -/
abbrev Inspect (F : Type) := (Plan F × Log) × ℕ × ℕ
abbrev Echo (F : Type) := Info F × ℕ
def echo (q : Cache F) (o i : ℕ) : Echo F := (prefixAt q i o,recent q i o)

theorem pay_echo (a : ι → Inspect F) :
    Paid F a (fun i => echo (a i).1.1.fast (a i).2.1 (a i).2.2)
      (fun i => Fast.price (a i).1.1.fast) := by
  let z := fun i => (((a i).1.1.fast,(a i).2.2),(a i).2.1)
  have u := Paid.input (a:=a) (F:=F) (T:=fun i => Fast.price (a i).1.1.fast)
  exact ((u.fst.fst.fst.fst.pair u.snd.snd).pair u.snd.fst).seq
    ((paid_prefix z).pair (paid_recent z))

theorem pay_update (a : ι → Inspect F) :
    Paid F a (fun i => (a i).1.1.update (a i).1.2 (a i).2.1 (a i).2.2)
      (fun i => Fast.price (a i).1.1.fast) := by
  have y := Fixed.var (F:=F) (X:=Inspect F × Echo F)
  have v := y.fst.fst.fst
  have o := y.fst.snd.fst
  have i := y.fst.snd.snd
  have x := v.fst.fst.fst.fst.fst
  have e := (y.snd.fst.snd.fst.fst.eq (.num 0)).by_test
    (fix_initial v (x.snd.get i)) (y.fst.fst.snd.get y.snd.snd)
  exact (Paid.input.pair (pay_echo a)).thenFixed
    (fix_act e y.snd.fst.fst.fst i o (fix_loc x o i) (fix_same v o i) (fix_mix v o i))
    (fun _ => price_pos _)

theorem pay_latest (a : ι → Inspect F) :
    Paid F a (fun i => (a i).1.1.latest (a i).1.2 (a i).2.1 (a i).2.2)
      (fun i => Fast.price (a i).1.1.fast) := by
  have y := Fixed.var (F:=F) (X:=(Inspect F × Echo F) × Token)
  have p := pay_echo a
  have z := Paid.input (a:=a) (F:=F) (T:=fun i => Fast.price (a i).1.1.fast)
  have w := (z.fst.pair (p.snd.pair z.snd.snd)).seq (pay_update _)
  exact ((z.pair p).pair w).thenFixed ((y.fst.snd.fst.snd.fst.fst.eq (.num 0)).by_test
    (fix_initial y.fst.fst.fst.fst y.fst.fst.snd.snd) y.snd) (fun _ => price_pos _)

/-! Pay for the single write of the new pivot token and for the whole outer pass. -/
abbrev Write (F : Type) := (Plan F × ℕ) × Log

theorem pay_write (a : ι → Write F) :
    Paid F a (fun i => (a i).1.1.write (a i).1.2 (a i).2)
      (fun i => stepTime (a i).1.1.fast) := by
  have h : Budget (fun i => stepTime (a i).1.1.fast) := fun _ => (step_size _).2.2
  have y := Fixed.var (F:=F) (X:=Write F)
  have v := Fixed.var (F:=F) (X:=Write F × Token)
  have t := fixed_peak y.fst.fst.fst.fst.fst.fst.fst y.fst.snd
  have l := ((y.fst.fst.pair y.snd).pair (y.fst.snd.pair t)).paid a h
  have q := l.seq ((pay_update _).mono (fun i => (step_size (a i).1.1.fast).1))
  exact (Paid.input.pair q).thenFixed (v.fst.snd.put v.fst.fst.snd v.snd) h

theorem pay_history (a : ι → Plan F) :
    Paid F a (fun i => history (a i)) (fun i => charge (a i).fast) := by
  have b : Budget (fun i => charge (a i).fast) := fun _ => (space _).2.2.2
  have y := Fixed.var (F:=F) (X:=Plan F)
  have n := fix_records y.fst.fst.fst.fst.fst
  exact Paid.loop (n:=fun i => (a i).file.count) (s:=fun i => (a i).log)
    (U:=fun i => stepTime (a i).fast) b (fun _ => (step_size _).2.2) 1
    (fun i => by rw [Nat.cast_one,one_mul];exact (space _).2.2.1)
    (n.paid a b) (fix_log.paid a b) (pay_write _)

/-! Extension-chain searches are bounded by the prefix length. This does not require a balance assumption. -/
theorem depth_le (p : ℕ) (tip : Mem ℕ) (o : ℕ) (e : i < x.width) :
    (act x p tip o i).depth ≤ o := by
  induction o with
  | zero => rw [act_zero _ _ e];exact le_rfl
  | succ o ih =>
    let y := event x p tip o
    have h : (y.bind.slot i).depth ≤ o := ih
    rw [act_step p tip _ e]
    split
    · change (y.bind.change y.bind.tables i).depth ≤ o+1
      rw [Bind.change,ite_eq_left (Restitch.large _ _)]
      split
      · split
        · split
          · exact Nat.succ_le_succ h
          exact Nat.le_succ_of_le h
        exact Nat.zero_le _
      exact Nat.zero_le _
    exact Nat.le_succ_of_le ih

/-! Charge the search and the final selector lookup separately. The binary-search range is the length of the actual extension chain. -/
abbrev Choice (F : Type) := (Cache F × ℕ) × Token × ℕ

def costOf (y : Choice F) := Fast.price y.1.1 + logFactor y.2.1.size

theorem pay_level (a : ι → Choice F) :
    Paid F a (fun i => level (a i).1.1.1.1.1 (a i).2.1 (a i).2.2)
      (fun i => (logFactor (a i).2.1.size:ℝ)) := by
  have y := Fixed.var (F:=F) (X:=Choice F × ℕ)
  have t := y.fst.snd.fst
  have r := (y.snd.lt t.snd.fst).branch (fix_touches y.fst.fst.fst.fst.fst.fst
    (t.snd.snd.get y.snd) y.fst.snd.snd) (.bit true)
  have z := Fixed.var (F:=F) (X:=Choice F)
  have k := Bisect.paid (a:=a) (f:=fun i =>
    memberAt (a i).1.1.1.1.1 (a i).2.1 (a i).2.2)
    (T:=fun _ => 1) (fun _ => le_rfl) z.snd.fst.snd.fst
    (r.paid (fun j : ι × ℕ => (a j.1,j.2)) (fun _ => le_rfl))
  simp only [mul_one] at k
  exact k

theorem pay_choice (a : ι → Choice F × ℕ) :
    Paid F a (fun i => selectorAt (a i).1.1.1 (a i).1.1.2 (a i).1.2.1 (a i).1.2.2 (a i).2)
      (fun i => Fast.price (a i).1.1.1) := by
  have b : Budget (fun i => Fast.price (a i).1.1.1) := fun _ => price_pos _
  have z := Fixed.var (F:=F) (X:=Choice F × ℕ)
  have g := ((z.fst.fst.fst.pair z.fst.snd.snd).pair (z.fst.snd.fst.snd.snd.get z.snd)).paid a b
  have u := g.seq (paid_prefix _)
  have y := Fixed.var (F:=F) (X:=(Choice F × ℕ) × Info F)
  have q := y.fst.fst.fst.fst.fst.fst.fst
  have k := y.fst.snd
  have j := y.fst.fst.fst.snd
  have i := y.fst.fst.snd.snd
  have t := y.fst.fst.snd.fst.snd
  have m := (i.lt (fix_size q)).both (k.lt t.fst)
  have e := (k.eq (.num 0)).either (y.snd.fst.fst.eq j).neg
  have d := k.pair (fix_loc q (t.snd.get k) j)
  have f := (Fixed.num (X:=(Choice F × ℕ) × Info F) (F:=F) 0).pair (Fixed.num 0)
  refine ((Paid.input.pair u).thenFixed (m.branch (e.branch d f) f) b).congr ?_
  intro i
  simp only [selectorAt, Bool.or_eq_true,decide_eq_true_iff,Bool.not_eq_true',decide_eq_false_iff_not]
  rfl

theorem pay_selector (a : ι → Choice F) :
    Paid F a (fun i => selector (a i).1.1 (a i).1.2 (a i).2.1 (a i).2.2)
      (fun i => costOf (a i)) := by
  have g := (pay_level a).mono (U:=fun i => costOf (a i)) (fun i =>
    le_add_of_nonneg_left (zero_le_one.trans (price_pos _)))
  exact (Paid.input.pair g).seq ((pay_choice _).mono (fun i => le_add_of_nonneg_right (Nat.cast_nonneg (logFactor (a i).2.1.size))))

/-! Construct the sparse archive and give uniform charged access to the slot header and any one selector. -/
abbrev Library (F : Type) := Plan F × Log
def build (y : Start F) : Library F :=
  let q := compact y.1 y.2.1 y.2.2
  (q,history q)

theorem pay_build (a : ι → Start F) (l : ∀ i, (a i).2.1 ≤ (a i).1.1.1.1.width) :
    Paid F a (fun i => build (a i)) (fun i => charge (a i).1) := by
  have u := pay_plan a l
  exact u.pair (u.seq (pay_history _))

def rate (q : Cache F) := Fast.price q + logFactor q.1.1.1.count
def recordAt (y : Inspect F) := y.1.1.latest y.1.2 y.2.1 y.2.2
def slotAt (y : Inspect F) := openAt y.1.1 y.1.2 y.2.1 y.2.2
def header (s : Slot) := (s.1,s.depth)

theorem rate_le (q : Cache F) : Fast.price q ≤ rate q := le_add_of_nonneg_right (by positivity)
theorem rate_pos (q : Cache F) : 1 ≤ rate q := (price_pos q).trans (rate_le q)

theorem pay_header (a : ι → Inspect F) :
    Paid F a (fun i => header (slotAt (a i))) (fun i => Fast.price (a i).1.1.fast) := by
  have v := pay_latest a
  exact v.fst.pair v.snd.fst

theorem pay_entry (a : ι → Inspect F × ℕ)
    (l : ∀ i, (recordAt (a i).1).size ≤ (a i).1.1.1.file.count) :
    Paid F a (fun i => (slotAt (a i).1).table (a i).2) (fun i => rate (a i).1.1.1.fast) := by
  let u : ι → Choice F := fun i => (((a i).1.1.1.fast,(a i).1.2.2),recordAt (a i).1,(a i).2)
  have b := Paid.input (F:=F) (a:=a) (T:=fun i => rate (a i).1.1.1.fast)
  have e := b.fst.seq ((pay_latest _).mono (fun _ => rate_le _))
  have t : Paid F a u (fun i => rate (a i).1.1.1.fast) :=
    (b.fst.fst.fst.fst.fst.pair b.fst.snd.snd).pair (e.pair b.snd)
  exact t.seq ((pay_selector u).mono (fun i =>
    add_le_add le_rfl (Nat.cast_le.mpr (logFactor_mono (l i)))))

structure Fits (y : Start F) : Prop where
  fresh : y.1 = cache y.1.1.1.1 y.1.1.1.2
  good : Good y.1.1.1.1 y.1.1.1.2
  nested : Nested y.1.1.1.1
  root : Roots y.1.1.1.1
  row : y.1.1.1.1.rows ≤ y.1.1.1.1.width
  count : y.2.1 ≤ y.1.1.1.1.width

theorem Fits.correct {y : Start F} (g : Fits y) (h : o ≤ y.1.1.1.1.count) (e : i < y.1.1.1.1.width) :
    slotAt (build y,o,i) = act y.1.1.1.1 y.2.1 y.2.2 o i := by
  change openAt (compact y.1 y.2.1 y.2.2) (history (compact y.1 y.2.1 y.2.2)) o i = _
  conv_lhs => rw [g.fresh]
  exact recover g.good g.nested g.root g.row _ _ h e

end NR53.Branched.Restitch.Slim
