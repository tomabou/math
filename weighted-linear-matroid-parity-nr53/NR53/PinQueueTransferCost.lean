import NR53.PinQueueShadow
import NR53.SplitPinExpires
import NR53.PinQueueView

/-! Adding a candidate checks one pile and reclassifies an active axis at its absolute deadline. The capped view bounds the cost even for malformed machine inputs. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Reader.Collect.Splitter
open Roll Finset Rapid PriorityTree PriorityTree.Index
open Front
open scoped Classical
variable {F : Type} [Field F] {n i j q k H d : ℕ} {z w : Layer F}
  {s t : Finset ℕ} {r : Row} {R : PriorityTree.Index.Table} {ι : Type*} {X : Type}
open Front.Pile
variable {v : View F} {A : X → View F} {J : X → ℕ} {B : X → PriorityTree.Index.Table} {T : ι → ℝ}

def query (v : View F) (i : ℕ) : Query F :=
  let x := pile v i
  let j := pin v i
  ((x.1,min x.2.1 v.1.2,x.2.2),pile v j,j)

def feed (v : View F) (R : PriorityTree.Index.Table) (i : ℕ) :=
  if decide (0 < (pile v i).2.1) then
    Index.write v.1.1 R (pin v i) i (v.2.1 + wake (query v i))
  else R

theorem Shadow.wake_eq (u : Shadow n z v) (g : Good n z) (h : i ∈ live n z) :
    v.2.1 + wake (query v i) = due v.2.1 z i := by
  obtain ⟨b,t⟩ := on_list.mp h
  obtain ⟨e,y,_⟩ := active_pin g b t
  have l : (pile v i).2.1 ≤ v.1.2 := by
    rw [pile,slice_height]
    exact (Nat.sub_le _ _).trans (u.cap _ b)
  simp only [query,min_eq_left l,Prod.mk.eta]
  simp only [u.stack _ h,u.center _ h,u.stack _ (on_list.mpr ⟨e,y⟩),due]
  exact congrArg (v.2.1 + ·) (expired (i:=⟨i,b⟩) g t)

theorem feed_ok (u : Shadow n z v) (g : Good n z)
    (b : i < n) (y : pile v i = z.2.2 i)
    (a : Indexed n (grid v.2.1 z (s.filter (fun i => active z i = true))) R) :
    Indexed n (grid v.2.1 z ((insert i s).filter (fun i => active z i = true))) (feed v R i) := by
  by_cases e : active z i = true
  · have t := on_list.mpr ⟨b,e⟩
    rw [feed,y,ite_eq_left (show decide (0 < (z.2.2 i).2.1) = true from e),
      u.count,u.center _ t,u.wake_eq g t,filter_insert,ite_eq_left e]
    exact a.adjoin (active_pin g b e).1 b
  have k : decide (0 < (z.2.2 i).2.1) ≠ true := e
  rw [feed,y,ite_eq_right k,filter_insert,ite_eq_right e]
  exact a

theorem Shadow.moved (u : Shadow n z v) (g : Good n z) (h : i ∈ leaving n z) :
    pile (lower v (v.2.1+Rapid.width z)) i = (descend z).2.2 i := by
  obtain ⟨l,b,_⟩ := leaves.mp h
  have k := on_list.mpr ⟨l,(grid_live.mp ((band_live (d:=0) g).mp b)).2.1⟩
  rw [(descends g l b).1,← u.stack _ k]
  exact (slice_twice ..).symm

/-! Until all minimum entries have been erased, the current winner is one of the remaining minimum entries. -/
theorem one_more (s : Finset ℕ) (i : ℕ) (f : Mem ℕ) :
    eraseAll f (insert i s) = store (eraseAll f s) i 0 := by
  funext j
  by_cases h : j = i
  · simp [eraseAll,h]
  simp [eraseAll,h,store_other _ _ h]

theorem another (g : Good n z) (a : pending z = true)
    (b : s.card < (leaving n z).card)
    (h : Holds n (eraseAll (grid d z (live n z) (pivot z)) s) r) :
    let j := winner (root n r)
    j ∈ leaving n z ∧ j ∉ s := by
  have e : ∃ i ∈ leaving n z, i ∉ s := by
    by_contra! t
    exact b.not_ge (card_le_card fun i u => t i u)
  obtain ⟨i,w,y⟩ := e
  obtain ⟨l,c,u⟩ := leaves.mp w
  have m : eraseAll (grid d z (live n z) (pivot z)) s i ≠ 0 := by
    rw [eraseAll,ite_eq_right y]
    exact (band_live g).mp c
  obtain ⟨f,k,_⟩ := h.present m
  obtain ⟨o,t,v⟩ := h.minimum f
  rw [eraseAll,ite_eq_right y,band_value g c,u] at k
  have p : winner (root n r) ∉ s := by
    intro x;exact t (by rw [eraseAll,ite_eq_left x])
  rw [eraseAll,ite_eq_right p] at t v
  have j := (band_live g).mpr t
  have b₁ := (band_min g a).2.1 _ o j
  rw [band_value g j] at v
  exact ⟨leaves.mpr ⟨o,j,le_antisymm (Nat.le_of_add_le_add_left (v.trans_le k)) b₁⟩,p⟩

/-! Transfer only the tied minima. Each step deletes the chosen axis from the original row and conditionally inserts it into the child. -/
abbrev Pair := Row × PriorityTree.Index.Table
def transfer (v : View F) (x : Pair) : Pair :=
  let i := winner (root v.1.1 x.1)
  (assign v.1.1 x.1 i 0,feed v x.2 i)

def wave (v : View F) (r : Row) := scan (r,Index.init) (fun _ => transfer v)

def reroute (v : View F) (j : ℕ) (r : Row) (k : ℕ) :=
  let x := wave v r k
  install v.1.1 x.2 j x.1

def belowView (v : View F) (z : Layer F) := lower v (v.2.1 + Rapid.width z)

structure Moved (n : ℕ) (v : View F) (z : Layer F) (s : Finset ℕ) (x : Pair) : Prop where
  part : s ⊆ leaving n z
  old : Holds n (eraseAll (grid v.2.1 z (live n z) (pivot z)) s) x.1
  fresh : Indexed n (grid (v.2.1 + Rapid.width z) (descend z)
    (s.filter (fun i => active (descend z) i = true))) x.2

theorem wave_progress (u : Shadow n z v) (g : Good n z) (a : pending z = true)
    (h : Holds n (grid v.2.1 z (live n z) (pivot z)) r)
    (m : k ≤ (leaving n z).card) :
    ∃ s, s.card = k ∧ Moved n v z s (wave (belowView v z) r k) := by
  induction k with
  | zero =>
    refine ⟨∅,card_empty,empty_subset _,?_,?_⟩
    · have y (f : Mem ℕ) : eraseAll f ∅ = f := by funext i; simp [eraseAll]
      rw [y];exact h
    have t : (∅ : Finset ℕ).filter (fun i => active (descend z) i = true) = ∅ := by ext; simp
    rw [t];exact empty_rows ..
  | succ k ih =>
    obtain ⟨s,e,b⟩ := ih (by omega)
    let x := wave (belowView v z) r k
    let i := winner (root n x.1)
    have y : i ∈ leaving n z ∧ i ∉ s := another g a (by omega) b.old
    have l := (leaves.mp y.1).1
    have f := (g.saves a).1.inside
    refine ⟨insert i s,by rw [card_insert_of_notMem y.2,e],?_⟩
    change Moved n v z (insert i s) (transfer (belowView v z) x)
    have c : (belowView v z).1.1 = n := u.count
    simp only [transfer,c]
    refine ⟨insert_subset y.1 b.part,?_,?_⟩
    · rw [one_more];exact b.old.set l 0
    exact feed_ok (u.left g a) f l (u.moved g y.1) b.fresh

theorem rerouted (u : Shadow n z v) (g : Good n z) (a : pending z = true)
    (h : Holds n (grid v.2.1 z (live n z) (pivot z)) r) :
    Arranged n (v.2.1 + Rapid.width z) (descend z)
      (reroute (belowView v z) (pivot z) r (leaving n z).card) := by
  obtain ⟨s,e,b⟩ := wave_progress u g a h le_rfl
  obtain rfl := eq_of_subset_of_card_le b.part e.symm.le
  have c : (belowView v z).1.1 = n := u.count
  simp only [reroute,c]
  exact assemble g a b.fresh b.old

/-! Scanning the original axes once initializes the directory. The cap is the sum of initial pile heights. -/
def firstView (z : Layer F) : View F := ((z.1.1.1,Roll.depth z),0,z)
def loadRows (v : View F) := scan Index.init (fun i r => feed v r i)
def rows (v : View F) := loadRows v v.1.1

theorem first_stack (z : Layer F) (i : ℕ) : pile (firstView z) i = z.2.2 i :=
  slice_zero _

theorem shadow_zero (g : Good n z) : Shadow n z (firstView z) := by
  refine ⟨g.size,?_,fun i _ => first_stack z i,fun _ _ => rfl,fun _ _ => rfl⟩
  intro i l
  let j : Fin z.1.1.1 := ⟨i,l.trans_eq g.size.symm⟩
  exact single_le_sum (f:=fun k : Fin z.1.1.1 => (z.2.2 k.val).2.1)
    (fun _ _ => Nat.zero_le _) (mem_univ j)

theorem load_ok (g : Good n z) (b : k ≤ n) :
    Indexed n (grid 0 z ((range k).filter (fun i => active z i = true)))
      (loadRows (firstView z) k) := by
  induction k with
  | zero =>
    have e : (range 0).filter (fun i => active z i = true) = ∅ := by ext; simp
    rw [e]; exact empty_rows ..
  | succ k ih =>
    rw [range_add_one]
    exact feed_ok (shadow_zero g) g (by omega) (first_stack z k) (ih (by omega))

theorem rows_ok (g : Good n z) : Arranged n 0 z (rows (firstView z)) := by
  change Arranged n 0 z (loadRows (firstView z) z.1.1.1)
  rw [g.size]; exact load_ok g le_rfl

/-! A candidate insertion costs one bounded search followed by the two path updates. -/
section
variable [DecidableEq F]

theorem fixed_query (p : Fixed F A) (y : Fixed F J) :
    Fixed F (fun x => query (A x) (J x)) := by
  have u := fixed_pile p y
  have j := fixed_center p y
  have q := u.fst.pair ((fixed_cap u.snd.fst p.fst.snd).pair u.snd.snd)
  exact q.pair ((fixed_pile p j).pair j)

theorem paid_lookup (p : Fixed F A) (y : Fixed F J) (a : ι → X) (h : Budget T)
    (b : ∀ i, (logFactor (A (a i)).1.2 : ℝ) ≤ T i) :
    Paid F a (fun i => wake (query (A (a i)) (J (a i)))) T := by
  apply ((fixed_query p y).paid a h).seq
  apply (paid_wake _).mono
  intro i
  exact (Nat.cast_le.mpr (logFactor_mono (min_le_right _ _))).trans (b i)

theorem paid_feed (p : Fixed F A) (u : Fixed F B) (y : Fixed F J) (a : ι → X) (h : Budget T)
    (c : ∀ i, (logFactor (A (a i)).1.1 : ℝ) ≤ T i)
    (b : ∀ i, (logFactor (A (a i)).1.2 : ℝ) ≤ T i) :
    Paid F a (fun i => feed (A (a i)) (B (a i)) (J (a i))) T := by
  have v := Fixed.var (F:=F) (X:=X × ℕ)
  have q := (Fixed.var.paid a h).pair (paid_lookup p y a h b)
  have r := v.fst.seq p
  have o := q.seq (Index.paid_write r.fst.fst (v.fst.seq u) (v.fst.seq (fixed_center p y))
    (v.fst.seq y) (r.snd.fst.inc v.snd) _ h c)
  have t := ((Fixed.num 0).lt (fixed_pile p y).snd.fst).paid a h
  exact Paid.choose h t (o.pull Subtype.val) ((u.paid a h).pull Subtype.val)

end

/-! Initialization costs one scan of the axes and one logarithmic directory and deadline computation per candidate. -/
section

def rate (v : View F) := logFactor v.1.1 + logFactor v.1.2
def bill (v : View F) (k : ℕ) := (k+1) * rate v

theorem rate_pos (v : View F) : 0 < rate v :=
  Nat.add_pos_left (logFactor_pos _) _

theorem bill_low (v : View F) (k : ℕ) : rate v ≤ bill v k :=
  Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

theorem rate_budget (a : ι → View F) : Budget (fun i => (rate (a i) : ℝ)) :=
  Budget.of_nat (fun _ => rate_pos _)

theorem bill_budget (a : ι → View F) (k : ι → ℕ) :
    Budget (fun i => (bill (a i) (k i) : ℝ)) :=
  Budget.of_nat (fun _ => (rate_pos _).trans_le (bill_low _ _))

theorem enough_steps (v : View F) (k : ℕ) :
    (k:ℝ) * rate v ≤ (1:ℕ) * (bill v k : ℝ) := by
  rw [Nat.cast_one,one_mul,← Nat.cast_mul]
  exact Nat.cast_le.mpr (Nat.mul_le_mul_right _ (Nat.le_succ _))

variable [DecidableEq F]

theorem paid_fresh : Paid F (@id (Layer F)) firstView Roll.span := by
  have u := Fixed.var (F:=F) (X:=Layer F)
  exact ((u.fst.fst.fst.paid id Roll.enough).pair depth_cost).pair
    (((Fixed.num 0).pair u).paid id Roll.enough)

theorem paid_rows (a : ι → View F) :
    Paid F a (fun i => rows (a i)) (fun i => (bill (a i) (a i).1.1 : ℝ)) := by
  let l := fun i => (a i).1.1
  let f := fun i => loadRows (a i)
  have h := bill_budget a l
  have p := Fixed.var (F:=F) (X:=View F)
  apply Paid.loop (n:=l) (s:=f) h (rate_budget a) 1 (fun _ => enough_steps ..)
    (p.fst.fst.paid a h) (Index.fixed_init.paid a h)
  have t := Fixed.var (F:=F) (X:=(View F × ℕ) × PriorityTree.Index.Table)
  exact paid_feed t.fst.fst t.snd t.fst.snd
    (fun j : Tick l => ((a j.1,j.2.val),f j.1 j.2.val))
    ((rate_budget a).pull (fun j : Tick l => j.1))
    (fun _ => Nat.cast_le.mpr (Nat.le_add_right ..))
    (fun _ => Nat.cast_le.mpr (Nat.le_add_left ..))

end

/-! Per-event cost of the delete and optional reinsertion including all accesses to the row roots. -/
section
variable [DecidableEq F] {P : X → Pair} {Y : X → Row} {K : X → ℕ}

theorem paid_transfer (v : Fixed F A) (x : Fixed F P) (a : ι → X) :
    Paid F a (fun i => transfer (A (a i)) (P (a i))) (fun i => (rate (A (a i)) : ℝ)) := by
  have b := rate_budget (fun i => A (a i))
  have u := paid_top v.fst.fst x.fst.fst a b
    (fun _ => Nat.cast_le.mpr (Nat.le_add_right ..))
  have q := (Fixed.var.paid a b).pair u.fst.fst.snd
  have t := Fixed.var (F:=F) (X:=X × ℕ)
  have w := t.fst.seq v
  have z := t.fst.seq x
  apply q.seq
  exact (paid_assign w.fst.fst z.fst t.snd (.num 0) _ b
    (fun _ => Nat.cast_le.mpr (Nat.le_add_right ..))).pair
    (paid_feed w z.snd t.snd _ b (fun _ => Nat.cast_le.mpr (Nat.le_add_right ..))
      (fun _ => Nat.cast_le.mpr (Nat.le_add_left ..)))

theorem paid_wave (v : Fixed F A) (r : Fixed F Y) (t : Fixed F K) (a : ι → X) :
    Paid F a (fun i => wave (A (a i)) (Y (a i)) (K (a i)))
      (fun i => (bill (A (a i)) (K (a i)) : ℝ)) := by
  let l := fun i => K (a i)
  let f := fun i => wave (A (a i)) (Y (a i))
  have b := bill_budget (fun i => A (a i)) l
  have h := rate_budget (fun i => A (a i))
  have z := r.pair Index.fixed_init
  apply Paid.loop (n:=l) (s:=f) b h 1 (fun _ => enough_steps ..) (t.paid a b) (z.paid a b)
  have q := Fixed.var (F:=F) (X:=(X × ℕ) × Pair)
  exact paid_transfer (q.fst.fst.seq v) q.snd (fun j : Tick l => ((a j.1,j.2.val),f j.1 j.2.val))

theorem paid_reroute (v : Fixed F A) (j : Fixed F J) (r : Fixed F Y) (t : Fixed F K)
    (a : ι → X) :
    Paid F a (fun i => reroute (A (a i)) (J (a i)) (Y (a i)) (K (a i)))
      (fun i => (bill (A (a i)) (K (a i)) : ℝ)) := by
  have b := bill_budget (fun i => A (a i)) (fun i => K (a i))
  have q := (Fixed.var.paid a b).pair (paid_wave v r t a)
  have x := Fixed.var (F:=F) (X:=X × Pair)
  exact q.seq (paid_install (x.fst.seq v).fst.fst x.snd.snd (x.fst.seq j) x.snd.fst _ b
    (fun _ => Nat.cast_le.mpr ((Nat.le_add_right ..).trans (bill_low _ _))))

end

end NR53.Phys.Reader.Collect.Splitter
