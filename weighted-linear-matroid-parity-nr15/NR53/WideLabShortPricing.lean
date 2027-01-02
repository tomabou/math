import NR53.WideLabShortChip
import NR53.PostSteps

/-! Pay only for the addressed coordinates of a required update. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Replace.Partial
open Finset Nested
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {n i j k d t : ℕ} {w : Grove} {f : Rule F} {V : Grid F} {b : Bool}
  {r : Change F} {a : Ids} {x : Mem F}

abbrev Offer (F : Type) := Mem Bool × Ids × Change F × Mem F

def trigger (u : Offer F) := u.1 u.2.2.1.1

def fee (p : Mem Bool) (a : Ids) (r : Change F) : ℝ :=
  if p r.1 then (a.1:ℝ)+1 else 1

theorem enough (p : Mem Bool) (a : Ids) (r : Change F) : 1 ≤ fee p a r := by
  unfold fee
  split <;> simp

theorem apply_paid (u : ι → Offer F) (h : Budget T)
    (e : ∀ i, ((u i).2.1.1:ℝ) ≤ T i) :
    Paid F u (fun i => applyOne (u i).2.1 (u i).2.2.1 (u i).2.2.2) T := by
  have v := Fixed.var (F:=F) (X:=Offer F)
  have p := Fixed.var (F:=F) (X:=(Offer F × ℕ) × Mem F)
  have z := p.fst.fst.snd
  have k := z.fst.snd.get p.fst.snd
  have y := z.snd.snd
  have a := z.snd.fst
  have b := (y.get k).add ((y.get a.fst).mul (a.snd.get k))
  exact v.snd.fst.fst.payScan v.snd.snd.snd (p.snd.put k b) u h e

def each (w : Grove) (i j : ℕ) (r : Change F) (x : Mem F) : Offer F :=
  (w.mask i,enumerate (w.mask j) w.width,r,x)

def one (w : Grove) (i j : ℕ) (r : Change F) :=
  fee (w.mask i) (enumerate (w.mask j) w.width) r

theorem single_paid (w : ι → Grove) (i j : ι → ℕ) (r : ι → Change F) (v : ι → Mem F)
    (q : ∀ l, Placed (w l) (j l) (r l)) (c : ∀ l, Covers (w l) (i l) (v l)) :
    Paid F (fun l => each (w l) (i l) (j l) (r l) (v l))
      (fun l => chip (r l) (v l)) (fun l => one (w l) (i l) (j l) (r l)) := by
  let u := fun l => each (w l) (i l) (j l) (r l) (v l)
  let T := fun l => one (w l) (i l) (j l) (r l)
  let f := fun l => trigger (u l)
  have b : Budget T := fun _ => enough ..
  have z := Fixed.var (F:=F) (X:=Offer F)
  have t : Paid F u f T := (z.fst.get z.snd.snd.fst.fst).paid u b
  have a := apply_paid (F:=F) (fun l : {l // f l = true} => u l) (b.pull Subtype.val)
    (fun l => by
      change _ ≤ fee (u l).1 (u l).2.1 (u l).2.2.1
      rw [fee,ite_eq_left (show (u l).1 (u l).2.2.1.1 = true from l.property)]
      exact le_add_of_nonneg_right zero_le_one)
  exact (Paid.choose (b:=fun l => applyOne (u l).2.1 (r l) (v l))
      (d:=v) b t a Paid.input.snd.snd.snd).congr (fun l => by
    split
    · exact applyOne_eq (enumerate_spec _ _) (q l) _
    next h => exact (skip (c l) h).symm)

/-! Reverse order for old columns and forward order for adaptive replacements. -/
def index (b : Bool) (i t : ℕ) := if b then i-1-t else t

def step (b : Bool) (i : ℕ) (A : Mem (Change F)) (x : Mem F) :=
  scan x (fun u y => chip (A (index b i u)) y)

theorem early (b : Bool) (h : t < i) : index b i t < i := by
  cases b <;> simp [index] <;> omega

theorem local_step (u : w.Sound) (g : Indexed w (action b f V))
    (h : i < w.count) (v : Covers w i (V i)) (p : t ≤ i) :
    Covers w i (step b i (action b f V) (V i) t) := by
  induction t with
  | zero => exact v
  | succ t ih =>
    have y := early b (show t < i from p)
    exact closed u (g _ (y.trans h)) y h (ih (by omega))

theorem at_old (f : Rule F) (V : Grid F) (i : ℕ) (x : Mem F) (p : t ≤ i) :
    seq true f V (i-t) (step true i (action true f V) x t) = seq true f V i x := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [← ih (by omega)]
    have a : i-t = (i-(t+1))+1 := by omega
    rw [a,seq]
    simp only [advance,LinearMap.comp_apply,step,scan,index,action,adjust,↓reduceIte]
    rw [show i-1-t = i-(t+1) by omega]

theorem at_new (f : Rule F) (V : Grid F) (i t : ℕ) (x : Mem F) :
    step false i (action false f V) x t = seq false f V t x := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change chip (action false f V t) (step false i (action false f V) x t) = _
    rw [ih,seq]
    rfl

theorem ready (b : Bool) (f : Rule F) (V : Grid F) (i : ℕ) :
    step b i (action b f V) (V i) i = seq b f V i (V i) := by
  cases b
  · exact at_new ..
  have a := at_old f V i (V i) (le_refl _)
  rw [Nat.sub_self,seq] at a
  exact a

/-! Count visits to each pivot across all live ancestry tests. -/
section
open Grove

def ids (w : Grove) (j : ℕ) := enumerate (w.mask j) w.width

theorem ids_size (w : Grove) (j : ℕ) : (ids w j).1 = (w.area j).card := by
  let z := ids w j
  have v : Lists (w.mask j) w.width z := enumerate_spec _ _
  have e : w.area j = (range z.1).image z.2 := by
    ext i
    rw [area,mem_filter,mem_range,mem_image]
    constructor
    · rintro ⟨h,a⟩
      obtain ⟨k,b,y⟩ := v.all _ h a
      exact ⟨k,mem_range.mpr b,y⟩
    rintro ⟨k,b,rfl⟩
    exact v.valid _ (mem_range.mp b)
  rw [e,card_image_of_injOn,card_range]
  exact fun _ a _ b => v.inject _ (mem_range.mp a) _ (mem_range.mp b)

def rowFare (w : Grove) (A : Mem (Change F)) (i : ℕ) :=
  (w.width:ℝ)+1+∑ j ∈ range w.count, one w i j (A j)

theorem fare_min (w : Grove) (A : Mem (Change F)) (i : ℕ) :
    (w.width:ℝ)+1 ≤ rowFare w A i :=
  le_add_of_nonneg_right (sum_nonneg (fun _ _ => zero_le_one.trans (enough ..)))

theorem serial (b : Bool) (A : Mem (Change F)) (h : i < w.count) :
    (∑ t ∈ range i, one w i (index b i t) (A (index b i t))) ≤ rowFare w A i := by
  have p : Set.InjOn (index b i) (↑(range i) : Set ℕ) := by
    intro u a v y e
    have g : u < i := mem_range.mp a
    have k : v < i := mem_range.mp y
    cases b <;> simp [index] at e <;> omega
  have y : (range i).image (index b i) ⊆ range w.count := by
    intro k q
    obtain ⟨t,r,rfl⟩ := mem_image.mp q
    exact mem_range.mpr ((early b (mem_range.mp r)).trans h)
  have m := sum_image (f:=fun j => one w i j (A j)) p
  rw [← m]
  exact (sum_le_sum_of_subset_of_nonneg y
    (fun _ _ _ => zero_le_one.trans (enough ..))).trans
    (le_add_of_nonneg_left (by positivity))

theorem incidence (p : Placed w j r) (g : w.Low d) :
    (∑ i ∈ range w.count, one w i j r) ≤ (w.count:ℝ)+d*((w.area j).card:ℝ) := by
  have u : r.1 < w.width := mem_range.mp (mem_filter.mp p.1).1
  have k (i : ℕ) : one w i j r =
      1 + if r.1 ∈ w.area i then ((w.area j).card:ℝ) else 0 := by
    change fee (w.mask i) (ids w j) r = _
    simp only [fee,ids_size,area,mem_filter,mem_range,u,true_and]
    split <;> ring
  simp_rw [k]
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one,← sum_filter,sum_const,nsmul_eq_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (g _ u)) (by positivity))

/-! The sparse substitution takes area plus width times squared height. -/
def effort (w : Grove) (d : ℕ) : ℝ :=
  ((w.count:ℝ)+1)*(w.width+w.count+1:ℝ) + (w.width:ℝ)*(d:ℝ)^2

theorem effort_min (w : Grove) (d : ℕ) : w.overhead ≤ effort w d :=
  le_add_of_nonneg_right (by positivity)

theorem sumFare {A : Mem (Change F)} (p : Indexed w A) (g : w.Low d) :
    (∑ i ∈ range w.count, rowFare w A i) ≤ effort w d := by
  simp only [rowFare,sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  rw [sum_comm]
  have q := sum_le_sum (s:=range w.count) fun j v => incidence (p j (mem_range.mp v)) g
  refine (add_le_add le_rfl q).trans ?_
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum]
  have t : (∑ j ∈ range w.count, ((w.area j).card:ℝ)) ≤ w.width*(d:ℝ) :=
    by exact_mod_cast g.volume
  have m := mul_le_mul_of_nonneg_left t (Nat.cast_nonneg (α:=ℝ) d)
  unfold effort
  linarith only [m,Nat.cast_nonneg (α:=ℝ) w.count,Nat.cast_nonneg (α:=ℝ) w.width]

end

/-! Combine the actual sparse walks with a per-slot charge. -/
abbrev Row (F : Type) := (ℕ × Mem Bool) × Mem Ids × Mem (Change F) × Mem F

def args (w : Grove) (i : ℕ) (r : Mem (Change F)) (x : Mem F) : Row F :=
  ((i,w.mask i),tab (0,fun _ => 0) w.count (ids w),r,x)

theorem pick_index {X : Type} (b : Bool) {n t : X → ℕ} (u : Fixed F n) (v : Fixed F t) :
    Fixed F (fun x => index b (n x) (t x)) := by
  cases b
  · exact v
  exact (u.dec (.num 1)).dec v

set_option maxHeartbeats 800000 in
theorem paid_sequence (b : Bool) (w : ι → Grove) (i : ι → ℕ) (R : ι → Mem (Change F))
    (V : ι → Grid F) (f : ι → Rule F)
    (h : ∀ l, i l < (w l).count)
    (s : ∀ l, (w l).Sound)
    (p : ∀ l, Indexed (w l) (action b (f l) (V l)))
    (r : ∀ l j, j < i l → R l j = action b (f l) (V l) j)
    (c : ∀ l, Covers (w l) (i l) (V l (i l))) :
    Paid F (fun l => args (w l) (i l) (R l) (V l (i l)))
      (fun l => seq b (f l) (V l) (i l) (V l (i l)))
      (fun l => rowFare (w l) (action b (f l) (V l)) (i l)) := by
  let A := fun l => action b (f l) (V l)
  let y := fun l => args (w l) (i l) (R l) (V l (i l))
  let q := fun l => step b (i l) (A l) (V l (i l))
  let T := fun l => rowFare (w l) (A l) (i l)
  let U := fun l t => one (w l) (i l) (index b (i l) t) (A l (index b (i l) t))
  have e : Budget T := fun _ => (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans
    (fare_min ..)
  have k : Paid F y (fun l => q l (i l)) T := by
    refine Paid.amortized (n:=i) (s:=q) (U:=U) e (fun _ _ _ => enough ..) 1
      (fun l => by simpa using serial b (A l) (h l)) Paid.input.fst.fst
      Paid.input.snd.snd.snd ?_
    let j := fun l : Tick i => index b (i l.1) l.2.val
    have g (l : Tick i) := early b l.2.isLt
    let u := fun l : Tick i => ((y l.1,l.2.val),q l.1 l.2.val)
    have d : Budget (fun l : Tick i => U l.1 l.2.val) := fun _ => enough ..
    have z := Fixed.var (F:=F) (X:=(Row F × ℕ) × Mem F)
    have v := z.fst.fst
    have o := pick_index b v.fst.fst z.fst.snd
    have a := (v.fst.snd.pair ((v.snd.fst.get o).pair
      ((v.snd.snd.fst.get o).pair z.snd))).paid u d
    have a' : Paid F u
        (fun l => each (w l.1) (i l.1) (j l) (A l.1 (j l)) (q l.1 l.2.val))
        (fun l => U l.1 l.2.val) := by
      refine a.congr ?_
      intro l
      change ((w l.1).mask (i l.1),tab (0,fun _ => 0) (w l.1).count (ids (w l.1)) (j l),
        R l.1 (j l),q l.1 l.2.val) = _
      rw [tab_in _ _ ((g l).trans (h l.1)),r _ _ (g l)]
      rfl
    exact a'.seq (single_paid (fun l => w l.1) (fun l => i l.1) j
      (fun l => A l.1 (j l)) (fun l => q l.1 l.2.val)
      (fun l => p _ _ ((g l).trans (h l.1)))
      (fun l => local_step (s _) (p _) (h _) (c _) l.2.isLt.le))
  exact k.congr fun _ => ready ..

/-! Variable-cost tabulation and the full mask index. -/
theorem variable_tab {I : Type*} {X Y : Type} {a : I → X} {n : I → ℕ}
    {T : I → ℝ} {U : I → ℕ → ℝ} {base : I → Y} {f : I → ℕ → Y}
    (ht : Budget T) (hu : ∀ i j, j < n i → 1 ≤ U i j) (k : ℕ)
    (bound : ∀ i, (∑ j ∈ range (n i), U i j) ≤ k * T i)
    (count : Paid F a n T) (init : Paid F a base T)
    (value : Paid F (fun j : Tick n => (a j.1,j.2.val))
      (fun j => f j.1 j.2.val) (fun j => U j.1 j.2.val)) :
    Paid F a (fun i => tab (base i) (n i) (f i)) T := by
  let s := fun i l => tab (base i) l (f i)
  apply Paid.amortized (s := s) ht hu k bound count
  · exact (init.thenFixed Fixed.var.empty ht).congr (by
      intro i; funext j; simp [s])
  · have u : Budget (fun j : Tick n => U j.1 j.2.val) := fun j => hu j.1 j.2.val j.2.isLt
    let arg := fun j : Tick n => ((a j.1,j.2.val),s j.1 j.2.val)
    have h := Paid.input (F := F) (a := arg) (T := fun j => U j.1 j.2.val)
    have v := (h.snd.pair h.fst.snd).pair (h.fst.seq value)
    have fix := Fixed.var (F := F) (X := (Mem Y × ℕ) × Y)
    exact (v.thenFixed (fix.fst.fst.put fix.fst.snd fix.snd) u).congr
      (fun j => tab_succ _ _ _)

def lists (w : Grove) := tab (0,fun _ => 0) w.count (ids w)

theorem listed (w : ι → Grove) :
    Paid F w (fun i => lists (w i)) (fun i => (w i).overhead) := by
  have v := Fixed.var (F:=F) (X:=Grove)
  have p := Fixed.var (F:=F) (X:=Grove × ℕ)
  have q := Fixed.var (F:=F) (X:=(Grove × ℕ) × ℕ)
  have f := (q.fst.fst.snd.snd.fst.get q.fst.snd).get q.snd
  refine Paid.tabulate (U:=fun i => ((w i).width:ℝ)+1) (f:=fun i => ids (w i))
    (Grove.enough w) (fun _ => by simp) 1 ?_ (v.fst.fst.paid w (Grove.enough w))
      (((Fixed.num 0).pair (Fixed.num 0).empty).paid w (Grove.enough w))
      (p.fst.fst.snd.enumerate f _ (fun _ => by simp) (fun _ => le_add_of_nonneg_right zero_le_one))
  intro i;unfold Grove.overhead;push_cast;rw [one_mul];gcongr <;> linarith

/-! A finite array of the earlier columns matches the padded report everywhere. -/
section
open Postorder
variable {y : Postorder.Job F}

abbrev oldMap (y : Postorder.Job F) := rule (F:=F) true y.1.2.1
abbrev oldData (y : Postorder.Job F) := Replace.rows y.1
abbrev oldAction (y : Postorder.Job F) := action true (oldMap y) (oldData y)
def oldValue (y : Postorder.Job F) (i : ℕ) := seq true (oldMap y) (oldData y) i (oldData y i)
def tabOld (y : Postorder.Job F) := tab (fun _ => 0) y.count (oldValue y)

theorem prior_eq (y : Postorder.Job F) (p : 0 < y.count) :
    y.previous = if y.count = 1 then (fun _ => tabOld y 0) else tabOld y := by
  have h (i) (u : i < y.count) : y.previous i = oldValue y i :=
    (output_ok true y.1 i u).2
  by_cases z : y.count = 1
  · rw [ite_eq_left z,tabOld,tab_in _ _ p,← h _ p]
    have e : Nat.clog 2 y.count = 0 := by simp [z]
    change (run true (oldMap y) (2*y.width) (Nat.clog 2 y.count) 0 (oldData y)).2.2 = _
    rw [e]
    change (fun _ => oldData y 0) = _
    rw [h _ p]
    rfl
  rw [ite_eq_right z]
  funext i
  by_cases a : i < y.count
  · rw [h _ a,tabOld,tab_in _ _ a]
  rw [tabOld,tab_out _ _ (le_of_not_gt a)]
  by_cases q : i < 2^Nat.clog 2 y.count
  · have u : ∀ j x, Pad (2*y.width) (oldMap y j x).2 :=
      fun j x k r => pad_rule true y.1.2.1 j x _ (by change y.width ≤ _;omega)
    have m : ∀ j, Pad (2*y.width) (oldData y j) := by
      intro j k r
      have b : y.width ≤ k := by omega
      change rectangle y.count y.width y.1.2.2 j k = 0
      by_cases o : j < y.count <;> simp [rectangle,tab,o,Nat.not_lt.mpr b]
    have g : y.previous i = oldValue y i :=
      (answers (d:=Nat.clog 2 y.count) u (fun j _ => m j) i q).2
    have b : oldData y i = 0 := by
      change rectangle y.count y.width y.1.2.2 i = _
      simp only [rectangle,tab_out _ _ (le_of_not_gt a)]
      rfl
    rw [g,oldValue,b,map_zero]
    rfl
  have v : Nat.clog 2 y.count ≠ 0 := by
    have t := Nat.le_pow_clog (by decide : 1 < 2) y.count
    intro e
    rw [e,pow_zero] at t
    omega
  change (run true (oldMap y) (2*y.width) (Nat.clog 2 y.count) 0 (oldData y)).2.2 i = _
  obtain ⟨d,e⟩ := Nat.exists_eq_succ_of_ne_zero v
  rw [e,pow_succ,mul_two] at q
  rw [e,run]
  simp [merge,append,tab,q]

/-! Construct the old displacements once before walking their sparse supports. -/
section
variable {z : ι → Postorder.Job F}

abbrev oldChanges (y : Postorder.Job F) :=
  tab ((0,fun _ => 0) : Change F) y.count (oldAction y)

theorem paid_data (z : ι → Postorder.Job F) :
    Paid F z (fun i => oldData (z i)) (fun i => (z i).overhead) := by
  have v := Fixed.var (F:=F) (X:=Postorder.Job F)
  have a := Fixed.var (F:=F) (X:=(Postorder.Job F × ℕ) × ℕ)
  refine v.fst.fst.payRect v.fst.snd.fst.fst
    ((a.fst.fst.fst.snd.snd.get a.fst.snd).get a.snd) z (Job.enough z) ?_
  intro i
  have r := Job.sizes (z i)
  exact ⟨(le_add_of_nonneg_right zero_le_one).trans r.1,
    (le_add_of_nonneg_right zero_le_one).trans r.2,
    (mul_le_mul (le_add_of_nonneg_right zero_le_one)
      (le_add_of_nonneg_right zero_le_one) (by positivity) (by positivity)).trans
      (Job.product _)⟩

theorem paid_changes (z : ι → Postorder.Job F) (h : ∀ i, 0 < (z i).width) :
    Paid F z (fun i => oldChanges (z i)) (fun i => (z i).overhead) := by
  let n := fun i => (z i).count
  let X := fun i => (z i,oldData (z i))
  let t := fun i => (z i).width
  have p := paid_rule (F:=F) (fun i => (z i).1.2.1) h true
  unfold Table.Calls at p
  have k := p.pull (fun j : Tick n => (j.1,j.2.val,oldData (z j.1) j.2.val))
  have a := Fixed.var (F:=F) (X:=(Postorder.Job F × Grid F) × ℕ)
  have b := Job.enough z
  refine (Paid.input.pair (paid_data z)).seq ?_
  refine Paid.tabulate (n:=n) (base:=fun _ => (0,fun _ => 0))
    (f:=fun i => oldAction (z i)) (U:=fun i => (t i:ℝ)) b (Budget.of_nat h) 1 ?_
    Paid.input.fst.fst.fst (((Fixed.num 0).pair (Fixed.lit 0).empty).paid X b) ?_
  · intro i
    rw [Nat.cast_one,one_mul]
    exact (mul_le_mul (le_add_of_nonneg_right zero_le_one)
      (le_add_of_nonneg_right zero_le_one) (by positivity) (by positivity)).trans
      (Job.product _)
  exact ((a.fst.fst.fst.snd.fst.pair (a.snd.pair (a.fst.snd.get a.snd))).paid _
    (Budget.of_nat (fun j : Tick n => h j.1))).seq k

def booth (y : Postorder.Job F) :=
  (y.shape,lists y.shape,oldChanges y,oldData y)

theorem paid_booth (z : ι → Postorder.Job F) (h : ∀ i, 0 < (z i).width) :
    Paid F z (fun i => booth (z i)) (fun i => (z i).overhead) := by
  have k := Job.paid_shape z
  exact k.pair ((k.seq (listed _)).pair ((paid_changes z h).pair (paid_data z)))

end

/-! Compute every old column by reverse substitution along its own branch. -/
structure Grounded (y : Postorder.Job F) (d : ℕ) : Prop where
  sound : y.shape.Sound
  low : y.shape.Low d
  inside : ∀ i < y.count, Covers y.shape i (oldData y i)

theorem Grounded.indexed (h : Grounded y d) : Indexed y.shape (oldAction y) := by
  intro j b
  have v : y.shape.pin j = (y.flags j).1 := tab_in 0 (fun k => (y.flags k).1) b
  have p := h.sound.has j b
  rw [v] at p
  refine ⟨p,?_⟩
  intro i a
  have e : i ≠ (y.flags j).1 := fun g => a (g.symm ▸ p)
  change tab 0 y.width (fun i => oldData y j i - unit F (y.flags j).1 i) i = 0
  by_cases u : i < y.width
  · rw [tab_in _ _ u,h.inside _ b _ a,unit,ite_eq_right e,sub_zero]
  exact tab_out _ _ (le_of_not_gt u)

abbrev Booth (F : Type) := Grove × Mem Ids × Mem (Change F) × Grid F

set_option maxHeartbeats 900000 in
theorem ready_old (z : ι → Postorder.Job F) (d : ι → ℕ)
    (g : ∀ i, Grounded (z i) (d i)) :
    Paid F (fun i => booth (z i)) (fun i => tabOld (z i))
      (fun i => effort (z i).shape (d i)) := by
  let n := fun i => (z i).count
  let A := fun i => oldAction (z i)
  let W := fun i => (z i).shape
  let T := fun i => effort (W i) (d i)
  let C := fun i => rowFare (W i) (A i)
  have b : Budget T := fun i => (Job.enough z i).trans (effort_min ..)
  have h (i j) : 1 ≤ C i j :=
    (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (fare_min ..)
  refine variable_tab (n:=n) (U:=C) (f:=fun i => oldValue (z i)) b
    (fun i j _ => h i j) 1 ?_ Paid.input.fst.fst.fst
      ((Fixed.lit 0).empty.paid _ b) ?_
  · intro i
    rw [Nat.cast_one,one_mul]
    exact sumFare (g i).indexed (g i).low
  have a := Fixed.var (F:=F) (X:=Booth F × ℕ)
  have y := a.fst
  have u := (a.snd.pair (y.fst.snd.snd.fst.get a.snd)).pair
    (y.snd.fst.pair (y.snd.snd.fst.pair (y.snd.snd.snd.get a.snd)))
  exact (u.paid (fun j : Tick n => (booth (z j.1),j.2.val)) (fun j : Tick n => h j.1 j.2.val)).seq
    (paid_sequence true (fun j : Tick n => W j.1) (fun j => j.2.val) (fun j => oldChanges (z j.1))
      (fun j => oldData (z j.1)) (fun j => oldMap (z j.1))
      (fun j => j.2.isLt) (fun j => (g j.1).sound) (fun j => (g j.1).indexed)
      (fun j k p => tab_in (0,fun _ => 0) (oldAction (z j.1)) (p.trans j.2.isLt))
      (fun j => (g j.1).inside _ j.2.isLt))

/-! Combine sparse old walks and chainwise odd-kernel products. -/
theorem paid_previous (z : ι → Postorder.Job F) (d : ι → ℕ)
    (g : ∀ i, Grounded (z i) (d i)) (p : ∀ i, 0 < (z i).count) :
    Paid F z (fun i => (z i).previous) (fun i => effort (z i).shape (d i)) := by
  have h := paid_booth z (fun i => Job.positive (g i).sound (p i))
  have v := (h.mono (fun i => effort_min _ (d i))).seq (ready_old z d g)
  have w := Fixed.var (F:=F) (X:=ℕ × Grid F)
  refine ((Paid.input.fst.fst.pair v).thenFixed
    ((w.fst.eq (.num 1)).by_test (w.snd.get (.num 0)).empty w.snd)
    (fun i => (Job.enough z i).trans (effort_min ..))).congr ?_
  intro i
  rw [prior_eq (z i) (p i)]

def charge (s : ℝ) (y : Postorder.Job F) (d : ℕ) :=
  effort y.shape d + y.shape.quote s

theorem effort_le (s : ℝ) (y : Postorder.Job F) (d : ℕ) :
    effort y.shape d ≤ charge s y d :=
  le_add_of_nonneg_right (zero_le_one.trans
    ((Job.enough (fun _ : Unit => y) ()).trans (Grove.quote_overhead s _)))

theorem slot_room (s : ℝ) (y : Postorder.Job F) (d : ℕ) :
    y.overhead ≤ charge s y d :=
  (effort_min ..).trans (effort_le ..)

theorem paid_table {s : ℝ} (P : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 < s)
    (z : ι → Postorder.Job F) (d : ι → ℕ)
    (g : ∀ i, Grounded (z i) (d i)) (p : ∀ i, 0 < (z i).count) :
    Paid F z (fun i => (z i).table) (fun i => charge s (z i) (d i)) := by
  have y := Paid.input (F:=F) (a:=z) (T:=fun i => charge s (z i) (d i))
  have u := (Job.paid_shape z).mono (fun i => slot_room s (z i) (d i))
  have v := (paid_previous z d g p).mono (fun i => effort_le s (z i) (d i))
  let q : ι → Grove.Request F := fun i => ((z i).shape,(z i).rows,(z i).previous)
  exact (u.pair (y.snd.snd.snd.pair v)).seq ((Grove.scan_paid P hs q).mono
    (fun i => le_add_of_nonneg_left (zero_le_one.trans
      ((Job.enough z i).trans (effort_min ..)))))

end

end NR53.Replace.Partial
