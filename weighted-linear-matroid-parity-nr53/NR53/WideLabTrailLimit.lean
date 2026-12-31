import NR53.WideLabTrailPrimer
import NR53.TileCore

/-! Enumerate the current path and its row and column strips. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Contacts.Remap.Trail
open Finset Nested PartialMove Grove
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {x : Work F} {w : Grove} {U V : Grid F} {σ : ℝ}
  {i j k a b c p q l m n d r u t o : ℕ}

section
variable (a : ι → Work F) (b : ι → ℕ) (z : ι → State F)
  (h : ∀ i, Room (a i) (b i) σ (T i))

section

include h

theorem paid_slots :
    Paid F (fun i => focus (a i) (b i) (z i))
      (fun i => (grove (a i)).path (b i)) T := by
  have v := Fixed.var (F:=F) (X:=Focus F)
  have u := Fixed.var (F:=F) (X:=Focus F × ℕ)
  have p := u.fst.fst
  exact v.fst.fst.snd.fst.fst.fst.enumerate
    ((p.fst.snd.snd.fst.get u.snd).eq p.snd) _ (fun i => (h i).enough)
    (fun i => (h i).count)

theorem paid_axes :
    Paid F (fun i => focus (a i) (b i) (z i))
      (fun i => (rows (a i) (b i),cols (a i) (b i))) T := by
  have v := Fixed.var (F:=F) (X:=Focus F)
  have u := Fixed.var (F:=F) (X:=Focus F × ℕ)
  have p := u.fst.fst
  have t := (p.fst.snd.fst.snd.snd.fst.get p.snd).get u.snd
  exact (v.fst.fst.fst.fst.enumerate t _ (fun i => (h i).enough)
    (fun i => (h i).dim)).pair (v.fst.fst.snd.fst.fst.snd.enumerate
      t _ (fun i => (h i).enough) (fun i => (h i).width))

theorem paid_ops :
    Paid F (fun i => focus (a i) (b i) (z i))
      (fun i => localOps (a i) (b i)) T := by
  have s := paid_slots a b z h
  have y := Paid.input (F:=F) (a:=fun i => focus (a i) (b i) (z i)) (T:=T)
  have v := Fixed.var (F:=F) (X:=Ids × Mem (Op F))
  have u := Fixed.var (F:=F) (X:=(Ids × Mem (Op F)) × ℕ)
  have n := (Fixed.num (F:=F) (X:=Ids × Mem (Op F)) 0).pair
    ((Fixed.lit 0).empty.pair (Fixed.lit 0).empty)
  exact (s.pair y.fst.fst.snd.snd.snd.fst).seq
    (v.fst.fst.payTab (n.pair n) (u.fst.snd.get (u.fst.fst.snd.get u.snd))
      _ (fun i => (h i).enough) (fun i => (h i).len))

end

/-! Sample each axis arrival by a scalar minimum along this path. -/
section

include h

theorem paid_clock :
    Paid F (fun i => focus (a i) (b i) (z i))
      (fun i => clocks (a i) (b i)) T := by
  let C := (Grove × Ids)
  let X : ι → C := fun i => (grove (a i),(grove (a i)).path (b i))
  let n := fun i => (a i).width
  let U := fun i => (length (a i) (b i):ℝ)
  have y := Paid.input (F:=F) (a:=fun i => focus (a i) (b i) (z i)) (T:=T)
  have t : Budget T := fun i => (h i).enough
  have u : Budget U := Budget.of_nat fun i => (h i).live
  refine (y.fst.fst.snd.fst.pair (paid_slots a b z h)).seq ?_
  refine Paid.tabulate (n:=n) (U:=U) (a:=X) (base:=fun _ => 0)
    (f:=fun i => arrival (a i) (b i)) t u 1 ?_ Paid.input.fst.fst.snd
    ((Fixed.num 0).paid X t) ?_
  · intro i
    rw [Nat.cast_one,one_mul,mul_comm]
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (a i).wide)
      (by positivity : (0:ℝ) ≤ length (a i) (b i))).trans (h i).area
  have x := Fixed.var (F:=F) (X:=C × ℕ)
  have v := Fixed.var (F:=F) (X:=(C × ℕ) × ℕ)
  have f := v.fst.fst
  have g := (f.fst.snd.snd.fst.get (f.snd.snd.get v.snd)).get v.fst.snd
  exact x.fst.snd.fst.minimum x.fst.snd.fst (g.branch v.snd f.snd.fst)
    (fun j : Tick n => (X j.1,j.2.val)) (fun j => u j.1) (fun _ => le_rfl)

end

end

/-! Pay for one partial-update factorization per active path. -/
section
open Elim
variable (a : ι → Work F) (b : ι → ℕ) (z : ι → State F)
  (h : ∀ i, Room (a i) (b i) σ (T i))

section

include h
variable (P : ProductSpec F σ (fun n b => b ≤ n)) (e : 2 < σ)
include P e

theorem dense_panels : Dense F σ (fun i => length (a i) (b i)) (fun i => (a i).span) :=
  ⟨P,e,fun i => (h i).live,fun i =>
    (length_small (grove (a i)) (b i)).trans ((a i).before.le.trans (a i).long)⟩

theorem dense_stripes : Dense F σ (fun i => length (a i) (b i)) (fun i => (a i).size) :=
  ⟨P,e,fun i => (h i).live,fun i =>
    (length_small (grove (a i)) (b i)).trans (a i).before.le⟩

theorem paid_lines :
    Paid F (fun i => focus (a i) (b i) (z i))
      (fun i => lines (a i) (b i) (z i).1) T := by
  let X := fun i => focus (a i) (b i) (z i)
  let Y := fun i => ((length (a i) (b i),(a i).span),(z i).1,localOps (a i) (b i))
  let B := fun i => WideChoice.tariff σ (length (a i) (b i)) (a i).span
  have v := Paid.input (F:=F) (a:=X) (T:=T)
  have y : Paid F X Y T :=
    ((paid_slots a b z h).fst.pair v.fst.fst.fst.snd.snd).pair
      (v.snd.fst.pair (paid_ops a b z h))
  have u := Paid.input (F:=F) (a:=Y) (T:=B)
  exact y.seq ((result_cost (dense_panels a b h P e) u.fst.fst u.fst.snd
    u.snd.fst u.snd.snd).mono (fun i => (h i).rate))

end

/-! Both orientations of the query array fit the same active budget. -/
section

include h
variable (P : ProductSpec F σ (fun n b => b ≤ n)) (e : 2 < σ)
include P e

theorem paid_panel :
    Paid F (fun i => focus (a i) (b i) (z i))
      (fun i => panel (a i) (b i) (z i).1) T := by
  have k := (paid_slots a b z h).fst
  have l := paid_lines a b z h P e
  have t := (paid_axes a b z h).fst
  exact (k.pair Paid.input.fst.fst.fst.snd.snd).pair
    (l.pair (t.pair (paid_clock a b z h)))

theorem paid_stripe :
    Paid F (fun i => focus (a i) (b i) (z i))
      (fun i => stripe (a i) (b i) (z i).1) T := by
  have k := (paid_slots a b z h).fst
  have l := paid_lines a b z h P e
  have t := (paid_axes a b z h).snd
  exact (k.pair Paid.input.fst.fst.fst.snd.fst).pair
    ((l.snd.pair l.fst).pair (t.pair (paid_clock a b z h)))

theorem paid_batches (r c : Bool) :
    Paid F (fun i => focus (a i) (b i) (z i))
      (fun i => collect r c (panel (a i) (b i) (z i).1)) T :=
  (paid_panel a b z h P e).seq ((paid_collect r c
    (fun i => panel (a i) (b i) (z i).1) (dense_panels a b h P e)).mono
    (fun i => (h i).panel _))

theorem paid_strips :
    Paid F (fun i => focus (a i) (b i) (z i))
      (fun i => collect false false (stripe (a i) (b i) (z i).1)) T :=
  (paid_stripe a b z h P e).seq ((paid_collect false false
    (fun i => stripe (a i) (b i) (z i).1) (dense_stripes a b h P e)).mono
    (fun i => (h i).stripe _))

end

end

/-! Scalar access programs for panel values and pending contact tickets. -/
section
variable {X : Type} {t₀ i₀ j₀ : X → ℕ} {m₀ : X → Mem (Grid F)}

theorem fixed_read (t : Fixed F t₀) (v : Fixed F m₀)
    (u : Fixed F i₀) (w : Fixed F j₀) :
    Fixed F (fun i => read (t₀ i) (m₀ i) (i₀ i) (j₀ i)) :=
  ((v.get (u.quot t)).get (u.rem t)).get w

theorem fixed_write (s : Bool) :
    Fixed F (fun y : (MatrixBatch F × ℕ) × ℕ => writeValue s y.1.1 y.1.2 y.2) := by
  have v := Fixed.var (F:=F) (X:=(MatrixBatch F × ℕ) × ℕ)
  have a := v.fst.fst
  have i := a.snd.fst.snd.get v.fst.snd
  have q := (Fixed.bit s).branch ((a.fst.get v.snd).get i) ((a.fst.get i).get v.snd)
  exact q.add (fixed_read a.snd.snd.fst a.snd.snd.snd v.fst.snd v.snd)

set_option maxHeartbeats 700000 in
theorem fixed_memory :
    Fixed F (fun y : (Fresh F × ℕ) × ℕ => memory y.1.1 y.1.2 y.2) := by
  have v := Fixed.var (F:=F) (X:=(Fresh F × ℕ) × ℕ)
  have x := v.fst.fst
  have d := x.snd.fst
  have u := x.snd.snd.snd
  have b := v.fst.snd
  have i := d.snd.snd.fst.snd.get b
  have j := v.snd
  have y := d.snd.snd.snd.get i
  have z := d.snd.snd.snd.get j
  have t := Runs.fixed_max y z
  have k := (x.snd.snd.fst.get t).inc (.num 1)
  have o := (x.fst.snd.get i).get j
  have p := (z.lt y).by_test u.snd.fst u.snd.snd
  have a := ((x.fst.fst.get i).get j).add (fixed_read d.fst.fst p b j)
  have c := (d.snd.fst.fst.get t).get i
  have r := (d.snd.fst.snd.get t).get j
  exact (u.fst.get j).branch
    ((o.fst.eq (.num 0)).by_test (k.pair (a.pair (c.pair r))) o) o

end

/-! Pay for the updated row and column strips. -/
section
open Elim
variable (a : ι → Work F) (b : ι → ℕ) (z : ι → State F)
  (h : ∀ i, Room (a i) (b i) σ (T i))

section

include h
variable (P : ProductSpec F σ (fun n b => b ≤ n)) (e : 2 < σ)
include P e

theorem paid_rows :
    Paid F (fun i => focus (a i) (b i) (z i))
      (fun i => updateRows (a i) (b i) (z i).1) T := by
  let X := fun i => focus (a i) (b i) (z i)
  have v := Paid.input (F:=F) (a:=X) (T:=T)
  have r := (paid_axes a b z h).fst
  have t := (paid_slots a b z h).fst
  have d : Paid F X (fun i => rowData (a i) (b i) (z i).1) T :=
    v.snd.fst.pair (r.pair (t.pair (paid_batches a b z h P e false false)))
  have y := (r.pair v.fst.fst.snd.fst.fst.snd).pair (v.snd.fst.pair d)
  exact y.seq (paid_scatter false _ (fixed_write false)
    (fun i => (h i).enough) (fun i => (h i).row_area))

theorem paid_both :
    Paid F (fun i => focus (a i) (b i) (z i))
      (fun i => updateAll (a i) (b i) (z i).1) T := by
  let X := fun i => focus (a i) (b i) (z i)
  have v := Paid.input (F:=F) (a:=X) (T:=T)
  have r := (paid_axes a b z h).snd
  have t := (paid_slots a b z h).fst
  have d : Paid F X (fun i => colData (a i) (b i) (z i).1) T :=
    v.snd.fst.pair (r.pair (t.pair (paid_strips a b z h P e)))
  have y := (r.pair v.fst.fst.fst.fst).pair ((paid_rows a b z h P e).pair d)
  exact y.seq (paid_scatter true _ (fixed_write true)
    (fun i => (h i).enough) (fun i => (h i).col_area))

end

/-! Every active chain fits its own two rectangular invoices. -/
section

include h
variable (P : ProductSpec F σ (fun n b => b ≤ n)) (e : 2 < σ)
include P e

theorem paid_fresh :
    Paid F (fun i => focus (a i) (b i) (z i))
      (fun i => fresh (a i) (b i) (z i)) T := by
  let X := fun i => focus (a i) (b i) (z i)
  have v := Paid.input (F:=F) (a:=X) (T:=T)
  have f := Fixed.var (F:=F) (X:=Focus F)
  have m := (f.fst.fst.snd.fst.snd.snd.fst.get f.fst.snd).paid X (fun i => (h i).enough)
  have n := (paid_slots a b z h).snd
  have p := paid_batches a b z h P e
  exact v.snd.pair ((paid_panel a b z h P e).pair
    (n.pair (m.pair ((p true false).pair (p false true)))))

theorem paid_active :
    Paid F (fun i => focus (a i) (b i) (z i))
      (fun i => active (a i) (b i) (z i)) T := by
  let X := fun i => focus (a i) (b i) (z i)
  have v := Paid.input (F:=F) (a:=X) (T:=T)
  have r := (paid_axes a b z h).fst
  have d := paid_fresh a b z h P e
  have y := (r.pair v.fst.fst.snd.fst.fst.snd).pair (v.snd.snd.pair d)
  exact (paid_both a b z h P e).pair (y.seq (paid_scatter false _ fixed_memory
    (fun i => (h i).enough) (fun i => (h i).row_area)))

end

end

/-! Only a chain top executes the updates. Other slots perform a single test. -/
def tick (σ : ℝ) (x : Work F) (k : ℕ) : ℝ :=
  1 + if (grove x).tops k = k then amount σ x k else 0

theorem tick_budget (σ : ℝ) (x : Work F) (k : ℕ) : 1 ≤ tick σ x k := by
  apply le_add_of_nonneg_right
  split
  · exact add_nonneg (invoice_nn ..) (invoice_nn ..)
  exact le_rfl

theorem paid_runAt (a : ι → Work F) (b : ι → ℕ) (z : ι → State F)
    (m : ∀ i, b i < (a i).count) (P : ProductSpec F σ (fun n t => t ≤ n)) (e : 2 < σ) :
    Paid F (fun i => focus (a i) (b i) (z i)) (fun i => runAt (a i) (b i) (z i))
      (fun i => tick σ (a i) (b i)) := by
  let X := fun i => focus (a i) (b i) (z i)
  let B := fun i => tick σ (a i) (b i)
  let t := fun i => decide ((grove (a i)).tops (b i) = b i)
  have v := Fixed.var (F:=F) (X:=Focus F)
  have u : Budget B := fun i => tick_budget _ _ _
  have r : Paid F X t B :=
    ((v.fst.fst.snd.snd.fst.get v.fst.snd).eq v.fst.snd).paid X u
  let D := {i // t i = true}
  have g (i : D) : Room (a i) (b i) σ (B i) := by
    have f : (grove (a i)).tops (b i) = b i := of_decide_eq_true i.property
    refine ⟨?_,length_pos (m i) f,e.le⟩
    rw [show B i = 1 + amount σ (a i) (b i) by simp [B,tick,f]]
    exact le_add_of_nonneg_left zero_le_one
  have l := paid_active (fun i : D => a i) (fun i => b i) (fun i => z i) g P e
  exact (Paid.choose (b:=fun i => active (a i) (b i) (z i)) (d:=z)
    u r l Paid.input.snd).congr (fun i => by simp only [runAt,t,decide_eq_true_eq])

/-! All contact queries and output tickets in one measured execution. -/
def cost (σ : ℝ) (x : Work F) := Remap.area x + ∑ k ∈ range x.count, tick σ x k

theorem area_cost (σ : ℝ) (x : Work F) : Remap.area x ≤ cost σ x :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ => zero_le_one.trans (tick_budget ..))

theorem paid_solved (P : ProductSpec F σ (fun n t => t ≤ n)) (e : 2 < σ)
    (a : ι → Work F) :
    Paid F a (fun i => solved (a i)) (fun i => cost σ (a i)) := by
  let n := fun i => (a i).count
  let B := fun i => cost σ (a i)
  let X := fun i => primer (a i)
  have b : Budget B := (budget a).grow (fun i => area_cost σ (a i))
  refine ((paid_primer a).mono (fun i => area_cost σ (a i))).seq ?_
  refine Paid.amortized (n:=n) (s:=fun i => launch (a i))
    (U:=fun i => tick σ (a i)) b (fun _ _ _ => tick_budget ..) 1 ?_
    Paid.input.snd.fst.fst.fst ?_ ?_
  · intro i
    rw [Nat.cast_one,one_mul]
    exact le_add_of_nonneg_left (zero_le_one.trans (budget a i))
  · have y := Fixed.lit (F:=F) (X:=Primer F) 0
    have z := ((Fixed.num 0).pair (y.pair (y.pair y))).empty.empty
    exact Paid.input.snd.snd.snd.snd.pair (z.paid X b)
  exact paid_runAt (fun j : Tick n => a j.1) (fun j => j.2.val)
    (fun j => launch (a j.1) j.2.val) (fun j => j.2.isLt) P e

/-! Each coordinate belongs to at most one chain top in each binary size class. -/
def anchors (w : Grove) := (range w.count).filter fun k => w.tops k = k

theorem length_sum (w : Grove) : (∑ k ∈ anchors w, (w.chain k).len) ≤ w.count := by
  refine le_trans (sum_le_sum (s:=anchors w) (fun k _ => w.length_le k)) ?_
  simp only [card_filter]
  rw [sum_comm]
  refine le_trans (sum_le_sum (g:=fun _ => 1) (fun i _ => ?_)) (by simp)
  rw [← card_filter]
  apply card_le_one.mpr
  intro j a k b
  exact (mem_filter.mp a).2.symm.trans (mem_filter.mp b).2

theorem listed_count (w : Grove) (k n : ℕ) (b : n ≤ w.width) :
    (enumerate (w.mask k) n).1 ≤ ((range n).filter fun i => i ∈ w.area k).card := by
  have l := enumerate_spec (w.mask k) n
  rw [← card_range (enumerate (w.mask k) n).1]
  apply card_le_card_of_injOn (enumerate (w.mask k) n).2
  · intro i u
    obtain ⟨t,m⟩ := l.valid i (mem_range.mp u)
    exact mem_filter.mpr ⟨mem_range.mpr t,mem_filter.mpr ⟨mem_range.mpr (t.trans_le b),m⟩⟩
  exact fun _ p _ q => l.inject _ (mem_range.mp p) _ (mem_range.mp q)

theorem touched_sum (g : w.Sound) (b : n ≤ w.width) :
    (∑ k ∈ anchors w, (enumerate (w.mask k) n).1) ≤ n*(logFactor w.width+1) := by
  refine le_trans (sum_le_sum (s:=anchors w) (fun k _ => listed_count w k _ b)) ?_
  simp only [card_filter]
  rw [sum_comm]
  refine le_trans (sum_le_sum (g:=fun _ => logFactor w.width+1) (fun i _ => ?_)) (by simp)
  rw [← card_filter,← card_range (logFactor _ + 1)]
  apply card_le_card_of_injOn w.level
  · intro t _
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right
      ((area_le _ _).trans (Nat.le_add_right _ 2))))
  intro t ht v hv e
  obtain ⟨a,c⟩ := mem_filter.mp ht
  obtain ⟨d,f⟩ := mem_filter.mp hv
  obtain ⟨u,y⟩ := mem_filter.mp a
  obtain ⟨l,z⟩ := mem_filter.mp d
  exact g.separated (mem_range.mp u) (mem_range.mp l) y z e c f

/-! Sum rectangular products over touched rows and columns separately. -/
theorem blocks_charge (a : Report F) (e : 2 ≤ σ) (p : a.1.1 ≤ d) :
    invoice σ a ≤ ((a.2.2.1.1:ℝ)+a.1.1)*((d:ℝ)^(σ-2)*a.1.2) := by
  have t : blocks a*a.1.1 ≤ a.2.2.1.1+a.1.1 := by
    rw [blocks,Nat.succ_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _
  have u : rate σ a ≤ a.1.1 * ((d:ℝ)^(σ-2)*a.1.2) :=
    (WideChoice.per_row e p le_rfl).trans
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg _))
  refine (mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (blocks a))).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast t) (by positivity)

def term (σ : ℝ) (d t : ℕ) := (d:ℝ)^(σ-2)*t

theorem panel_total (g : Legal x) (p : (grove x).Low d) (e : 2 ≤ σ) :
    (∑ k ∈ anchors (grove x), invoice σ (panel x k x.view)) ≤
      ((x.d:ℝ)*(logFactor x.width+1:ℝ)+x.count)*term σ d x.span := by
  calc
    _ ≤ ∑ k ∈ anchors (grove x), (((rows x k).1:ℝ)+length x k)*term σ d x.span :=
      sum_le_sum fun k _ => blocks_charge _ e (p.path g.order k)
    _ ≤ _ := by
      rw [← sum_mul,sum_add_distrib]
      apply mul_le_mul_of_nonneg_right _ (by unfold term;positivity)
      exact add_le_add (by exact_mod_cast touched_sum g.order g.size)
        (by exact_mod_cast length_sum (grove x))

theorem stripe_total (g : Legal x) (p : (grove x).Low d) (e : 2 ≤ σ) :
    (∑ k ∈ anchors (grove x), invoice σ (stripe x k x.view)) ≤
      ((x.width:ℝ)*(logFactor x.width+1:ℝ)+x.count)*term σ d x.size := by
  calc
    _ ≤ ∑ k ∈ anchors (grove x), (((cols x k).1:ℝ)+length x k)*term σ d x.size :=
      sum_le_sum fun k _ => blocks_charge _ e (p.path g.order k)
    _ ≤ _ := by
      rw [← sum_mul,sum_add_distrib]
      apply mul_le_mul_of_nonneg_right _ (by unfold term;positivity)
      exact add_le_add (by exact_mod_cast touched_sum g.order le_rfl)
        (by exact_mod_cast length_sum (grove x))

/-! The whole chain schedule is bounded by rectangular area times height to the excess product exponent. -/
def envelope (σ : ℝ) (x : Work F) (d : ℕ) :=
  Remap.area x + x.count +
    ((x.d:ℝ)*(logFactor x.width+1:ℝ)+x.count)*term σ d x.span +
    ((x.width:ℝ)*(logFactor x.width+1:ℝ)+x.count)*term σ d x.size

theorem cost_bound (g : Legal x) (p : (grove x).Low d) (e : 2 ≤ σ) :
    cost σ x ≤ envelope σ x d := by
  rw [cost]
  simp only [tick,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one]
  rw [← sum_filter]
  change Remap.area x + ((x.count:ℝ) + ∑ k ∈ anchors (grove x), amount σ x k) ≤ _
  simp only [amount,sum_add_distrib]
  unfold envelope
  rw [← add_assoc,← add_assoc]
  exact add_le_add (add_le_add le_rfl (panel_total g p e)) (stripe_total g p e)

theorem envelope_bound (x : Work F) (p : 0 < d) (e : 2 ≤ σ) :
    envelope σ x d ≤ 4 * Remap.area x * ((logFactor x.width:ℝ)+1) * (d:ℝ)^(σ-2) := by
  have a : 1 ≤ (d:ℝ)^(σ-2) :=
    Real.one_le_rpow (Nat.one_le_cast.mpr p) (sub_nonneg.mpr e)
  let L := (logFactor x.width:ℝ)+1
  have l : 1 ≤ L := le_add_of_nonneg_left (by positivity)
  have u : (x.count:ℝ) ≤ x.size := Nat.cast_le.mpr x.before.le
  have v : (x.count:ℝ) ≤ Remap.area x := u.trans (bounds x).2.2.1
  have y : Remap.area x ≤ Remap.area x*L*(d:ℝ)^(σ-2) :=
    (le_mul_of_one_le_right (by unfold Remap.area;positivity) l).trans
      (le_mul_of_one_le_right (by unfold Remap.area;positivity) a)
  have b : (x.d:ℝ)*L+x.count ≤ x.size*L := by
    have t : (x.d:ℝ)+x.count ≤ x.size := by
      exact_mod_cast Nat.le_succ (x.d+x.count)
    exact (add_le_add le_rfl (le_mul_of_one_le_right (by positivity) l)).trans
      (by rw [← add_mul]; exact mul_le_mul_of_nonneg_right t (by positivity))
  have c : (x.width:ℝ)*L+x.count ≤ x.span*L := by
    have t : (x.width:ℝ)+x.count ≤ x.span := by
      exact_mod_cast Nat.add_le_add_left x.before.le x.width
    exact (add_le_add le_rfl (le_mul_of_one_le_right (by positivity) l)).trans
      (by rw [← add_mul]; exact mul_le_mul_of_nonneg_right t (by positivity))
  have j := mul_le_mul_of_nonneg_right b
    (by positivity : 0 ≤ (d:ℝ)^(σ-2)*x.span)
  have k := mul_le_mul_of_nonneg_right c
    (by positivity : 0 ≤ (d:ℝ)^(σ-2)*x.size)
  unfold envelope term Remap.area
  unfold Remap.area at v y
  change _ + (((x.d:ℝ)*L+x.count)*_) + (((x.width:ℝ)*L+x.count)*_) ≤
    4 * _ * L * _
  linarith only [j,k,y,v]

end NR53.Contacts.Remap.Trail
