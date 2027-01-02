import NR53.Profile
import NR53.InverseCode
import NR53.Skew
import NR53.Embed
import NR53.Tables
import NR53.FixedLogic

/-! A single elimination with an additional output at each leaf. The backward part remains available for evaluating the next panel. -/
set_option autoImplicit false
namespace NR53.Elim.Priced
open Matrix Finset

section
variable {F : Type} [Field F] {n w t d k : ℕ} {A B : Table F} {X Y : Grid F}
  {v : Mem ℤ} {I : Type*} {s : ℝ}

section
variable [DecidableEq F]

namespace Node

def report (x : Node F) := (x.answer,forward x.v x.w x.t x.d x.X)

noncomputable def reportTree (F : Type) [Field F] [DecidableEq F] (s : ℝ) :
    Fork (Node F) (Data F) (Table F × Grid F) :=
  ⟨fun y => y.d,input,report,fun y => y.time s,lo,hi⟩

theorem report_second (P : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 ≤ s) :
    Paid F (fun x : Internal F => (x.val.input,x.val.lo.report))
      (fun x => x.val.hi.input) (fun x => x.val.time s) := by
  have a := Paid.input (F:=F) (a:=fun x : Internal F => (x.val.input,x.val.lo.report))
    (T:=fun x => x.val.time s)
  exact (a.fst.pair a.snd.fst).seq (second_call P hs)

theorem report_last (P : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 ≤ s) :
    Paid F (fun x : Internal F => ((x.val.input,x.val.lo.report),x.val.hi.report))
      (fun x => x.val.report) (fun x => x.val.time s) := by
  let i := fun x : Internal F => ((x.val.input,x.val.lo.report),x.val.hi.report)
  let T := fun x : Internal F => x.val.time s
  have a := Paid.input (F:=F) (a:=i) (T:=T)
  have z := (Fixed.num (F:=F) 0).empty.paid i (T:=T)
    (fun x => budget hs x.val)
  have prep := (((a.fst.fst.seq (first_call hs)).fst.fst).pair
    (z.pair a.fst.snd.snd)).pair (z.pair a.snd.snd)
  apply ((a.fst.fst.pair a.fst.snd.fst).pair a.snd.fst |>.seq (last_call P hs)).pair
  apply prep.seq
  have h := paid_stack (F:=F) (fun x : Internal F => x.val.half) (fun x => x.val.w)
    (fun x => x.val.t) (fun x => (fun _ => 0,x.val.lo.report.2))
    (fun x => (fun _ => 0,x.val.hi.report.2))
    (fun x => x.val.hpos) (fun x => (x.val.twice x.property).symm.le.trans x.val.fit) hs
  apply (h.snd.mono (U:=T) (fun x => by rw [← x.val.twice x.property]; exact le_rfl)).congr
  intro x
  conv_rhs => rw [← Nat.sub_add_cancel x.property,forward]
  rfl

theorem report_compiled (P : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 < s) :
    Paid F (fun x : Node F => (x.input,x.d)) report (fun x => x.time s) := by
  have z : Fixed F (fun _ : Data F => ((fun _ => (0:ℕ)),Formula.zeroGrid F) :
      Data F → Table F) := (Fixed.num 0).empty.pair (Fixed.lit 0).empty.empty
  refine (reportTree F s).implement (Instance.ratio hs) (budget hs.le) (z.pair z.snd) ?_ ?_ ?_
    (first_call hs.le) (report_second P hs.le) (report_last P hs.le)
  · intro x hx
    exact ⟨Nat.sub_add_cancel hx,Nat.sub_add_cancel hx⟩
  · exact fun x hx => x.split s hx
  · let I := {x : Node F // x.d = 0}
    have h := paid_leaf (fun x : I => x.val.w) (fun x => x.val.t) (fun x => x.val.X)
      (fun x => x.val.v) (fun x => x.val.pos.trans_le x.val.fit) (fun x => x.val.hw) hs.le
    have e : (fun x : I => x.val.n) = (fun _ => 1) := by
      funext x; simp [Instance.n,x.property]
    change Paid F (fun x : I => (((x.val.n,x.val.w,x.val.t),x.val.X),x.val.v))
      (fun x => x.val.report) (fun x => wideTime s x.val.n x.val.t)
    simp only [funext_iff.mp e]
    exact (h.pair h.snd).congr (fun x => by simp only [report,x.val.at_zero x.property,
      x.property,forward])

end Node

/-! Forward rows on the original input after padding. Priority is the negative coordinate number. -/
def profile (v : Mem ℤ) (n w t : ℕ) (X : Grid F) :=
  (eliminate v n w t X,forward v w (t+n) (depth n) (rectangle n t X))

theorem paid_profile (P : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 < s)
    (n w t : I → ℕ) (X : I → Grid F) (v : I → Mem ℤ)
    (hn : ∀ i, 0 < n i) (hw : ∀ i, w i ≤ t i) (ht : ∀ i, n i ≤ t i) :
    Paid F (fun i => (((n i,w i,t i),X i),v i))
      (fun i => profile (v i) (n i) (w i) (t i) (X i))
      (fun i => wideTime s (n i) (t i)) := by
  let a := fun i => (((n i,w i,t i),X i),v i)
  let T := fun i => wideTime s (n i) (t i)
  have h := wide_budget hn ht hs.le
  have side (i : I) : 2^depth (n i) ≤ 2*n i := pad_side (by decide) (hn i)
  let task : I → Node F := fun i =>
    ⟨⟨depth (n i),w i,t i+n i,rectangle (n i) (t i) (X i),
      (hw i).trans (Nat.le_add_right _ _),
      (side i).trans (by have := ht i; omega)⟩,v i⟩
  have u := Fixed.var (F := F) (X := Data F)
  have src := Paid.input (F := F) (a := a) (T := T)
  have y := Fixed.var (F := F) (X := (Data F × ℕ) × ℕ)
  have copy := Fixed.payRect u.fst.fst.fst u.fst.fst.snd.snd
    ((y.fst.fst.fst.snd.get y.fst.snd).get y.snd) a h
    (fun i => wide_box (hn i) (ht i) hs.le)
  obtain ⟨C,code⟩ := size_code F (by decide : 1 < 2) 1
  have dims := src.fst.fst.fst.seq (code.paid n (2*C) (T := T) (by
    intro i
    have e := (wide_box (hn i) (ht i) hs.le).1
    push_cast
    rw [mul_comm 2,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by unfold T; linarith [h i]) (Nat.cast_nonneg _)))
  have width := (u.fst.fst.snd.snd.inc u.fst.fst.fst).paid a h
  have pre : Paid F a (fun i => ((task i).input,(task i).d)) T :=
    (((dims.fst.fst.pair (src.fst.fst.snd.fst.pair width)).pair copy).pair src.snd).pair dims.snd
  obtain ⟨k,hk⟩ := double_bill hs.le
  exact pre.seq (((Node.report_compiled P hs).pull task).grow k
    (fun i => hk _ _ _ _ (side i) (by change t i+n i ≤ 2*t i; have := ht i; omega)))

theorem emitted (hw : w ≤ t) (v : Mem ℤ) (n : ℕ) (X : Grid F) :
    let z := profile v n w t X
    Reduced n w z.1 ∧ Forward v n w z.1 z.2 ∧ ∀ k ≤ n, Same k t X z.2 := by
  have le : n ≤ 2^depth n := Nat.le_pow_clog (by decide) n
  have ht := hw.trans (Nat.le_add_right t n)
  have a := forward_spec v (depth n) ht (rectangle n t X)
  refine ⟨(eliminate_spec v hw n X).2.1,
    ⟨fun i hi => a.pivot i (hi.trans_le le),fun i hi => a.inactive i (hi.trans_le le),
      fun i hi => a.precedes i (hi.trans_le le)⟩,?_⟩
  intro k e J _ j hj c
  simp only [profile]
  rw [← initial v ht (e.trans le) (rectangle n t X) j
    (fun b => (hj b).trans_le (Nat.le_add_right t n)) c]
  exact forall_congr' fun i => forall_congr' fun hi => by
    simp only [rectangle_in _ (hi.trans_le e) (hj _)]

end

/-! Complete the forward rows to a unit upper triangular matrix by inserting a unit row at every missing pivot. -/
namespace Leading

section

def priority (n : ℕ) := tab 0 n (fun j => -(j:ℤ))

abbrev Record (F : Type) := Table F × Grid F

def index (n : ℕ) (z : Record F) := back n n z.1.1

def upper (n : ℕ) (z : Record F) : Grid F :=
  rectangle n n (fun i j => if index n z i < n then z.2 (index n z i) j
    else if i = j then 1 else 0)

structure Good (n : ℕ) (X : Grid F) (z : Record F) : Prop where
  reduced : Reduced n n z.1
  rows : Forward (priority n) n n z.1 z.2
  initial : ∀ k ≤ n, Same k n X z.2

variable {z : Record F}

theorem good [DecidableEq F] (n : ℕ) (X : Grid F) :
    Good n X (profile (priority n) n n n X) := by
  obtain ⟨a,b,c⟩ := emitted (le_refl n) (priority n) n X
  exact ⟨a,b,c⟩

namespace Good
variable (g : Good n X z)
include g

theorem valid {i : ℕ} (l : i < n) (h : index n z i < n) : z.1.1 (index n z i) = i := by
  by_cases e : ∃ j < n, z.1.1 j = i
  · obtain ⟨j,jl,rfl⟩ := e
    rw [index,g.reduced.back_hit jl l]
  · push Not at e
    rw [index,back_miss _ _ _ _ e] at h
    exact (lt_irrefl _ h).elim

theorem actual {i j : ℕ} (a : i < n) (b : j < n) (h : z.1.1 i < n) :
    upper n z (z.1.1 i) j = z.2 i j := by
  rw [upper,rectangle_in _ h b,index,g.reduced.back_hit a h,ite_eq_left a]

theorem diagonal (i : Fin n) : block n n (upper n z) i i = 1 := by
  change upper n z i.val i.val = _
  by_cases e : index n z i.val < n
  · have a := g.valid i.isLt e
    have b := g.rows.pivot _ e (a.trans_lt i.isLt)
    rw [a] at b
    rw [upper,rectangle_in _ i.isLt i.isLt,ite_eq_left e,b]
  · rw [upper,rectangle_in _ i.isLt i.isLt,ite_eq_right e,ite_eq_left rfl]

theorem below (i j : Fin n) (h : j < i) :
    block n n (upper n z) i j = 0 := by
  change upper n z i.val j.val = _
  rw [upper,rectangle_in _ i.isLt j.isLt]
  split
  next e =>
    apply g.rows.precedes _ e _ j.isLt
    rw [g.valid i.isLt e]
    simp [priority,i.isLt,j.isLt,show j.val < i.val from h]
  · exact ite_eq_right (fun w => h.ne (Fin.ext w.symm))
end Good

end

/-! A common coordinate system for all kernels of leading principal submatrices. -/
section
open Skew

section
variable {z : Record F} {x : Fin n → F}

abbrev U (n : ℕ) (z : Record F) := block n n (upper n z)

def Short (k : ℕ) (x : Fin n → F) := ∀ i, k ≤ i.val → x i = 0

namespace Good
variable (g : Good n X z)
include g

theorem reflect (a : Short k (U n z *ᵥ x)) : Short k x := by
  classical
  intro i h
  by_contra b
  let S := univ.filter (fun j : Fin n => k ≤ j.val ∧ x j ≠ 0)
  have u : S.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,h,b⟩⟩
  let j := S.max' u
  obtain ⟨d,f⟩ := (mem_filter.mp (max'_mem S u)).2
  have r : (U n z *ᵥ x) j = x j := by
    rw [U,mulVec,dotProduct,sum_eq_single j]
    · rw [g.diagonal,one_mul]
    · intro l _ ne
      by_cases m : l < j
      · rw [g.below j l m,zero_mul]
      · have eq : x l = 0 := by
          by_contra! e
          have v := le_of_not_gt m
          exact ne (le_antisymm (le_max' S l (mem_filter.mpr
            ⟨mem_univ _,d.trans (show j.val ≤ l.val from v),e⟩)) v)
        rw [eq,mul_zero]
    · simp
  exact f (r.symm.trans (a j d))

theorem short (a : Short k x) : Short k (U n z *ᵥ x) := by
  intro i h
  rw [U,mulVec,dotProduct]
  apply sum_eq_zero
  intro j _
  by_cases b : j < i
  · exact mul_eq_zero_of_left (g.below i j b) _
  · exact mul_eq_zero_of_right _ (a j (h.trans (show i.val ≤ j.val from le_of_not_gt b)))

theorem regular : Regular (U n z) := by
  intro x e
  have r : Short 0 (U n z *ᵥ x) := fun i _ => congrFun e i
  exact funext (fun i => g.reflect r i (Nat.zero_le _))

theorem equations (e : k ≤ n) (x : Fin n → F) :
    Relation k X Fin.val x ↔ ∀ i : Fin n, index n z i.val < k → (U n z *ᵥ x) i = 0 := by
  rw [g.initial k e _ (fun i : Fin n => i.isLt) x]
  constructor
  · intro h i l
    have u := l.trans_le e
    change ∑ j : Fin n, upper n z i.val j.val * x j = 0
    simp only [upper,rectangle_in _ i.isLt (Fin.isLt _),ite_eq_left u]
    exact h _ l
  · intro h i l
    have u := l.trans_le e
    rcases (g.reduced.limit i u).eq_or_lt with b|b
    · exact sum_eq_zero fun j _ => by rw [g.rows.inactive i u b _ j.isLt,zero_mul]
    · have t := h ⟨_,b⟩ (by rw [index,g.reduced.back_hit u b]; exact l)
      change ∑ j : Fin n, upper n z (z.1.1 i) j.val * x j = 0 at t
      simpa only [g.actual u (Fin.isLt _) b] using t
end Good

end

/-! Writing a leading system using zero extension, with no assumptions about the other entries of the input. -/
theorem injections (h : k ≤ n) : Function.Injective (Fin.castLE h) :=
  fun _ _ t => Fin.ext (congrArg (@Fin.val n) t)

theorem zero_extend (h : k ≤ n) (x : Fin k → F) :
    Relation k X Fin.val (embed (Fin.castLE h) x) ↔ block k k X *ᵥ x = 0 := by
  have a (i : ℕ) : (∑ j : Fin n, X i j.val * embed (Fin.castLE h) x j) =
      ∑ j : Fin k, X i j.val * x j := dot_embed (Fin.castLE h) (fun j : Fin n => X i j.val) x
  simp only [Relation,a]
  exact ⟨fun g => funext fun i => g _ i.isLt,
    fun g i hi => congrFun g ⟨i,hi⟩⟩

theorem ne_extend (h : k ≤ n) (x : Fin k → F) (a : x ≠ 0) :
    embed (Fin.castLE h) x ≠ 0 := by
  intro e
  apply a
  ext i
  rw [← embed_at (injections h) x i,e]
  rfl

/-! One inverse contains directions for every singular leading principal block. A free pivot of the prefix is sufficient even for nullity greater than one. -/
section
variable {z : Record F} {x : Fin n → F}

section

theorem Short.out (h : k ≤ n) (v : Fin k → F) : Short k (embed (Fin.castLE h) v) := by
  intro i b
  apply embed_out
  intro j e
  subst i
  exact (not_le.mpr j.isLt) b

theorem Short.back (h : k ≤ n) (a : Short k x) : embed (Fin.castLE h) (x ∘ Fin.castLE h) = x := by
  apply embed_back (injections h)
  intro i u
  apply a
  exact le_of_not_gt (fun z => u ⟨_,z⟩ rfl)

namespace Good
variable (g : Good n X z)
include g

theorem missing (h : k ≤ n) (a : ¬ Regular (block k k X)) :
    ∃ j : Fin n, j.val < k ∧ k ≤ index n z j.val := by
  obtain ⟨v,b,c⟩ := singular_iff.mp a
  let x := embed (Fin.castLE h) v
  have m : Short k (U n z *ᵥ x) := g.short (Short.out h v)
  have e := (g.equations h x).mp ((zero_extend h v).mpr b)
  by_contra! t
  apply ne_extend h v c
  apply g.regular
  ext i
  rcases lt_or_ge i.val k with a|a
  · exact e i (t i a)
  · exact m i a

theorem recover (h : k ≤ n) (j : Fin n) (m : j.val < k) (u : k ≤ index n z j.val) :
    let y := fun i : Fin k => (U n z)⁻¹ (Fin.castLE h i) j
    block k k X *ᵥ y = 0 ∧ y ≠ 0 := by
  let x := fun i => (U n z)⁻¹ i j
  have e : U n z *ᵥ x = axis F j := by
    ext i
    change (U n z * (U n z)⁻¹) i j = _
    rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
      (regular_iff.mp g.regular)),one_apply]
    by_cases b : i = j <;> simp [axis,b]
  have r : Short k x := by
    apply g.reflect
    rw [e]
    intro i b
    have t : i ≠ j := fun g => (not_lt.mpr (show k ≤ j.val by rwa [g] at b)) m
    simp [axis,t]
  change block k k X *ᵥ (x ∘ Fin.castLE h) = 0 ∧ (x ∘ Fin.castLE h) ≠ 0
  rw [← zero_extend h,r.back h,g.equations h x,e]
  constructor
  · intro i b
    have t : i ≠ j := by intro t; subst i; omega
    simp [axis,t]
  · intro w
    have z : x = 0 := by
      rw [← r.back h,w]
      simp [embed]
    have d := congrFun e j
    rw [z,mulVec_zero] at d
    simp [axis] at d
end Good

end

/-! A singularity bit and a nonzero kernel vector for every leading submatrix. Rows of the output are indexed by the actual prefix length. -/
section
variable [DecidableEq F]

def eligible (a : Mem ℕ) (k j : ℕ) := decide (j < k) && !decide (a j < k)

def select (n : ℕ) (a : Mem ℕ) :=
  tab 0 (n+1) (fun k => largest (eligible a k) (fun _ => 0) n)

abbrev Result (F : Type) := Mem Bool × Grid F

def output (n : ℕ) (a b : Mem ℕ) (R : Grid F) : Result F :=
  (tab false (n+1) (fun k => eligible a k (b k)),
   rectangle (n+1) n (fun k i => R i (b k)))

def answer (n : ℕ) (X : Grid F) : Result F :=
  let z := profile (priority n) n n n X
  let a := index n z
  output n a (select n a) (invert n (upper n z)).2

def Computed (n : ℕ) (X : Grid F) (r : Result F) :=
  ∀ k ≤ n, (r.1 k = true ↔ ¬ Regular (block k k X)) ∧
    (r.1 k = true → let v := fun i : Fin k => r.2 k i.val
                    block k k X *ᵥ v = 0 ∧ v ≠ 0)

omit [DecidableEq F] in
theorem Good.spec (g : Good n X z) (e : k ≤ n) (a : Mem ℕ) (u : a = index n z)
    (R : Grid F) (q : block n n R = (U n z)⁻¹) :
    let b := select n a
    let j := b k
    (¬ Regular (block k k X) → eligible a k j = true) ∧
      (eligible a k j = true →
        let v := fun i : Fin k => R i.val j
        block k k X *ᵥ v = 0 ∧ v ≠ 0) := by
  subst a
  constructor
  · intro m
    obtain ⟨j,b,r⟩ := g.missing e m
    have h : eligible (index n z) k j.val := by simp [eligible,b,r]
    simpa only [select,tab_in _ _ (Nat.lt_succ_of_le e)] using
      (largest_spec _ (fun _ => 0) n j.val j.isLt h).1
  · intro m
    simp only [eligible,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_eq_eq_not,
      Bool.not_true,decide_eq_false_iff_not,not_lt] at m
    have r := g.recover e ⟨_,m.1.trans_le e⟩ m.1 m.2
    rw [← q] at r
    exact r

theorem correct (n : ℕ) (X : Grid F) : Computed n X (answer n X) := by
  let z := profile (priority n) n n n X
  have g : Good n X z := good n X
  have b := invert_spec n (upper n z)
  have h := b.2 (b.1.mpr (regular_iff.mp g.regular))
  intro k e
  have p := g.spec e _ rfl _ h
  simp only [answer,output,tab_in _ _ (Nat.lt_succ_of_le e),
    rectangle_in _ (Nat.lt_succ_of_le e) ((Fin.isLt _).trans_le e)]
  exact ⟨⟨fun r => singular_iff.mpr ⟨_,p.2 r⟩,p.1⟩,p.2⟩

end

end

end

end Leading

end

/-! Scalar loops for the priority, pivot index, selected free slots and kernel array. -/
section
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {s : ℝ}
  {n : I → ℕ} {T : I → ℝ} {X : I → Grid F}
namespace Leading

theorem paid_priority (q : Square n T) : Paid F n (fun i => priority (n i)) T := by
  have j := Fixed.var (F:=F) (X:=ℕ × ℕ)
  have a := ((Fixed.int 0).minus j.snd.asInt).congr
    (g:=fun x => -(x.2:ℤ)) (fun x => by simp)
  exact Fixed.payTab Fixed.var (Fixed.int 0) a n q.budget (fun i => q.line i le_rfl)

theorem paid_upper (q : Square n T) (a : I → Mem ℕ) (u : I → Grid F) :
    Paid F (fun i => (n i,a i,u i))
      (fun i => rectangle (n i) (n i) (fun k j => if a i k < n i then u i (a i k) j
        else if k = j then 1 else 0)) T := by
  let Z := ℕ × Mem ℕ × Grid F
  have v := Fixed.var (F:=F) (X:=Z)
  have t := Fixed.var (F:=F) (X:=(Z × ℕ) × ℕ)
  have b := t.fst.fst
  have c := b.snd.fst.get t.fst.snd
  have f := Fixed.by_test (t.fst.snd.eq t.snd) (Fixed.lit 1) (Fixed.lit 0)
  have g := Fixed.by_test (c.lt b.fst) ((b.snd.snd.get c).get t.snd) f
  exact Fixed.payRect v.fst v.fst g _ q.budget (fun i => q.grid i le_rfl le_rfl)

theorem paid_select (q : Square (fun i => n i+1) T) (a : I → Mem ℕ) :
    Paid F (fun i => (n i,a i)) (fun i => select (n i) (a i)) T := by
  have t := Fixed.var (F:=F) (X:=((ℕ × Mem ℕ) × ℕ) × ℕ)
  have v := Fixed.var (F:=F) (X:=ℕ × Mem ℕ)
  have b := (t.snd.lt t.fst.snd).both
    (((t.fst.fst.snd.get t.snd).lt t.fst.snd).neg)
  exact Fixed.tableMax (v.fst.inc (.num 1)) v.fst b (.int 0) _ q.budget
    (fun i => q.rect i le_rfl (Nat.lt_succ_self _))

theorem paid_output (q : Square (fun i => n i+1) T) (a b : I → Mem ℕ) (R : I → Grid F) :
    Paid F (fun i => (n i,a i,b i,R i)) (fun i => output (n i) (a i) (b i) (R i)) T := by
  let Z := ℕ × Mem ℕ × Mem ℕ × Grid F
  have v := Fixed.var (F:=F) (X:=Z)
  have x := Fixed.var (F:=F) (X:=Z × ℕ)
  have t := Fixed.var (F:=F) (X:=(Z × ℕ) × ℕ)
  have j := x.fst.snd.snd.fst.get x.snd
  have c := (j.lt x.snd).both (((x.fst.snd.fst.get j).lt x.snd).neg)
  have g := (t.fst.fst.snd.snd.snd.get t.snd).get (t.fst.fst.snd.snd.fst.get t.fst.snd)
  exact (Fixed.payTab (v.fst.inc (.num 1)) (.bit false) c _ q.budget
    (fun i => q.line i le_rfl)).pair (Fixed.payRect (v.fst.inc (.num 1)) v.fst g _ q.budget
      (fun i => q.grid i le_rfl (Nat.le_succ _)))

/-! P.15. All prefix null-vector queries in the cost of a single fast square elimination, for arbitrary fields. -/
theorem paid (P : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 < s)
    (n : I → ℕ) (X : I → Grid F) (p : ∀ i, 0 < n i) :
    Paid F (fun i => (n i,X i)) (fun i => answer (n i) (X i))
      (fun i => (n i:ℝ)^s) := by
  let T := fun i => (n i:ℝ)^s
  let z := fun i => profile (priority (n i)) (n i) (n i) (n i) (X i)
  let a := fun i => index (n i) (z i)
  have u : Square n T := ⟨p,fun i => pow_cover (p i) hs.le⟩
  have v : Square (fun i => n i+1) (fun i => (4:ℕ)*T i) := by
    refine ⟨fun i => Nat.succ_pos _,fun i => ?_⟩
    have b := Budget.of_nat p i
    push_cast
    nlinarith [u.area i]
  have x := Paid.input (F:=F) (a:=fun i => (n i,X i)) (T:=T)
  have r : Paid F (fun i => (n i,X i)) z T := by
    apply (((x.fst.pair (x.fst.pair x.fst)).pair x.snd).pair (x.fst.seq (paid_priority u))).seq
    apply (paid_profile P hs n n n X (priority ∘ n) p (fun _ => le_rfl)
      (fun _ => le_rfl)).mono
    intro i
    unfold wideTime T
    rw [← Real.rpow_add_one (by exact_mod_cast (p i).ne' : (n i:ℝ) ≠ 0),sub_add_cancel]
  have b : Paid F (fun i => (n i,X i)) a T :=
    ((x.fst.pair x.fst).pair r.fst.fst).seq
      (paid_slots F n n _ u.budget (fun i => u.line i le_rfl)).snd
  have w := (x.fst.pair (b.pair r.snd)).seq (paid_upper u a _)
  have e := (x.fst.pair w).seq (paid_invert P hs n _ p).snd
  have c := (x.fst.pair b).seq ((paid_select v a).grow (U:=T) 4 (fun _ => le_rfl))
  exact (x.fst.pair (b.pair (c.pair e))).seq
    ((paid_output v a _ _).grow 4 (fun _ => le_rfl))

end Leading
end

end NR53.Elim.Priced
