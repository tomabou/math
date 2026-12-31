import NR53.WideLabPrimal
import NR53.FlipFixed

/-! Encode reverse and forward products by a power-of-two list of old-column instructions. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Replace
open Finset Matrix Skew Wedge Wedge.Spin Elim
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n j k m d : ℕ} {κ : Packet F}
   {B E : (Fin n → F) ≃ₗ[F] (Fin n → F)} {ι : Type*} {T : ι → ℝ}
variable {o : Bool} {v z : Mem F}

def spanSize (k : ℕ) := 2 ^ Nat.clog 2 (k+1)

theorem span_lt (k : ℕ) : k < spanSize k :=
  Nat.le_pow_clog (by decide : 1 < 2) _

theorem span_bound (k : ℕ) : spanSize k ≤ 2*(k+1) :=
  pad_side (by decide) (Nat.succ_pos _)

theorem span_exact (k : ℕ) : 2 ^ Nat.clog 2 (spanSize k) = spanSize k := by
  refine le_antisymm ?_ (Nat.le_pow_clog (by decide) _)
  exact Nat.pow_le_pow_right (by decide)
    ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr le_rfl)

def tick (κ : Packet F) (j : ℕ) := oldRule κ.2.1 j (rows κ j)

def invertChip (t : Change F) : Change F := (t.1,fun i => 0 - t.2 i)

def stamp (o : Bool) (κ : Packet F) (k : ℕ) : Change F :=
  if k < κ.1 then if o then invertChip (tick κ (κ.1-1-k)) else tick κ k
  else (0, fun _ => 0)

theorem tick_pad (κ : Packet F) (k : ℕ) : Pad κ.2.1.1 (tick κ k).2 :=
  pad_rule true κ.2.1 k _

theorem stamp_pad (o : Bool) (κ : Packet F) (k : ℕ) : Pad κ.2.1.1 (stamp o κ k).2 := by
  intro j f
  unfold stamp
  split
  · split
    · change 0 - (tick κ _).2 j = _
      rw [tick_pad κ _ j f,sub_zero]
    exact tick_pad _ _ _ f
  rfl

def pitch (o : Bool) (κ : Packet F) (k : ℕ) : Directive :=
  ((stamp o κ k).1, fun _ => 0,0,0,fun _ => false)

def slope (o : Bool) (κ : Packet F) (k i : ℕ) :=
  (stamp o κ k).2 i + unit F (stamp o κ k).1 i

def batch (o : Bool) (x : Packet F × ℕ) : Packet F :=
  (x.2,(x.1.2.1.1 + x.2,tab (0,fun _ => 0,0,0,fun _ => false) x.2 (pitch o x.1)),
    rectangle x.2 (x.1.2.1.1 + x.2) (slope o x.1))

def turned (o : Bool) (κ : Packet F) := batch o (κ,spanSize κ.1)

theorem pitch_eq (o : Bool) (κ : Packet F) (u : k < spanSize κ.1) :
    tick (turned o κ) k = stamp o κ k := by
  have key : ((turned o κ).2.1.2 k).1 = (stamp o κ k).1 := by
    unfold turned batch
    simp only [tab_in _ _ u]
    rfl
  apply Prod.ext
  · exact key
  funext i
  by_cases b : i < (turned o κ).2.1.1
  · change tab 0 (turned o κ).2.1.1 (fun j => rows (turned o κ) k j - unit F ((turned o κ).2.1.2 k).1 j) i = _
    rw [tab_in _ _ b,key]
    have w : rows (turned o κ) k i = slope o κ k i := by
      rw [rows,rectangle_in _ (show k < (turned o κ).1 from u) b]
      exact rectangle_in _ u b
    rw [w,slope,add_sub_cancel_right]
  have f := le_of_not_gt b
  have h : κ.2.1.1 ≤ i := le_trans (Nat.le_add_right ..) f
  exact (tick_pad (turned o κ) k i f).trans (stamp_pad o κ k i h).symm

/-! Cancel each rank-one displacement at its own pivot, then verify the padded products on all vectors. -/
theorem step (κ : Packet F) (k : ℕ) (v : Mem F) :
    primal κ (k+1) v = primal κ k (chip (tick κ k) v) := by
  rw [primal,seq]
  rfl

theorem Represents.null (h : Represents n κ B) (u : k < κ.1) :
    (tick κ k).2 (tick κ k).1 = 0 := by
  obtain ⟨i,a,b⟩ := h.pivot k u
  have t : i.val < κ.2.1.1 := h.width.symm ▸ i.isLt
  simp only [tick,oldRule,a,tab_in _ _ t,b,unit,ite_true,sub_self]

theorem neutral (t : Change F) (h : t.2 t.1 = 0) (v : Mem F) :
    chip t (chip (invertChip t) v) = v := by
  funext j
  simp [chip_at,invertChip,h]

theorem stay (o : Bool) (κ : Packet F)
    (g : κ.1 ≤ k) (f : k ≤ spanSize κ.1) (z : Mem F) :
    primal (turned o κ) k z = primal (turned o κ) κ.1 z := by
  induction k, g using Nat.le_induction with
  | base => rfl
  | succ k h ih =>
    rw [step,pitch_eq o κ (by omega),stamp,ite_eq_right (not_lt_of_ge h)]
    have r : chip (0,fun _ => 0) z = z := by funext i; simp [chip_at]
    rw [r]
    exact ih (by omega)

theorem forward (κ : Packet F) (u : k ≤ κ.1) (z : Mem F) :
    primal (turned false κ) k z = primal κ k z := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    rw [step,pitch_eq false κ (Nat.lt_trans (show k < κ.1 from u) (span_lt _)),stamp,ite_eq_left (show k < κ.1 from u)]
    exact (ih (Nat.le_of_succ_le u) (chip (tick κ k) z)).trans (step κ k z).symm

theorem Represents.backward (h : Represents n κ B) (u : k ≤ κ.1) (z : Mem F) :
    primal κ κ.1 (primal (turned true κ) k z) = primal κ (κ.1-k) z := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    have e : κ.1-k = κ.1-1-k+1 := by omega
    have d : κ.1-(k+1) = κ.1-1-k := by omega
    rw [step (turned true κ),pitch_eq true κ (Nat.lt_trans (show k < κ.1 from u) (span_lt _)),stamp,
      ite_eq_left (show k < κ.1 from u),ite_eq_left rfl,ih (Nat.le_of_succ_le u),e,d,step,neutral _ (h.null (by omega))]

theorem Represents.real (h : Represents n κ B) (o : Bool) :
    Realizes (Equiv.refl _) (primal (turned o κ) (spanSize κ.1)) (if o then B.symm else B) := by
  intro z i
  rw [stay o κ (span_lt _).le le_rfl]
  cases o
  · rw [forward κ le_rfl]
    exact h.action _ i
  have a := h.action.then_apply (primal (turned true κ) κ.1 z) (B.symm (axis F i))
  rw [h.backward le_rfl, Nat.sub_self,LinearEquiv.apply_symm_apply] at a
  simpa [primal,seq,axis] using a.symm

/-! Extract the low-rank displacement factors actually computed by the replacement program. -/
section
variable {y : Packet F} {u : ℕ × Report F}

abbrev Factors (F : Type) := ℕ × Report F

def factor (o : Bool) (κ : Packet F) : Factors F :=
  (spanSize κ.1,solve true (turned o κ))

structure Press (n : ℕ) (u : Factors F) (E : (Fin n → F) ≃ₗ[F] (Fin n → F)) : Prop where
  positive : 0 < u.1
  key : ∀ k < u.1, (u.2.1 k).1 < n
  action : Realizes (Equiv.refl _) (transform u.1 u.2) E

theorem exact_product (h : 2 ^ Nat.clog 2 y.1 = y.1) :
    primal y y.1 = transform y.1 (solve true y) := by
  let f := rule (F:=F) true y.2.1
  have p : ∀ j z, Pad (2*y.2.1.1) (f j z).2 := fun j z k g =>
    pad_rule true _ j z k (by omega)
  have a : Start true f (rows y) (rows y) (2^Nat.clog 2 y.1) (2*y.2.1.1) 0 := by
    refine ⟨?_,fun j _ => by simp [adjust]⟩
    intro j _ i b
    have g : y.2.1.1 ≤ i := by omega
    by_cases e : j < y.1 <;> simp [rows,rectangle,tab,e,Nat.not_lt.mpr g]
  have z := (correct p a).eq
  rw [h,zero_add] at z
  exact z

theorem Represents.press (h : Represents n κ B) (w : 0 < n) (o : Bool) :
    Press n (factor o κ) (if o then B.symm else B) := by
  refine ⟨(Nat.zero_le _).trans_lt (span_lt _),?_,?_⟩
  · intro k b
    have r : ((factor o κ).2.1 k) = stamp o κ k :=
      ((output_ok true (turned o κ) k b).1).trans (pitch_eq o κ b)
    rw [r]
    unfold stamp
    have g (k) (b : k < κ.1) : (tick κ k).1 < n := by
      obtain ⟨i,j,_⟩ := h.pivot k b
      change (κ.2.1.2 k).1 < n
      rw [j]
      exact i.isLt
    split
    · split
      · exact g _ (by omega)
      exact g _ (by omega)
    exact w
  change Realizes _ (transform (turned o κ).1 (solve true (turned o κ))) _
  rw [← exact_product (y:=turned o κ) (span_exact κ.1)]
  exact h.real o

def Press.addr (a : Press n u E) (k : Fin u.1) : Fin n := ⟨_,a.key k.val k.isLt⟩

theorem Press.dot (a : Press n u E) (x : Fin n → F) (i : Fin n) :
    x ⬝ᵥ E (axis F i) =
      x i + ∑ k : Fin u.1, x (a.addr k) * u.2.2.1 k.val i.val := by
  let v : Mem F := fun j => if h : j < n then x ⟨j,h⟩ else 0
  have e (j : Fin n) : v j.val = x j := by simp [v]
  have z := a.action v i
  have r : read (Equiv.refl (Fin n)) v = x := funext e
  rw [r,transform_eq] at z
  rw [← z]
  simp only [read,Equiv.refl_apply,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,e]
  congr 1
  exact sum_congr rfl fun k _ => congrArg (· * _) (e (a.addr k))

/-! A pivot and one coefficient of the turned packet use fixed scalar probes. -/
theorem fixed_stamp (o : Bool) :
    Fixed F (fun x : Packet F × ℕ => (stamp o x.1 x.2).1) := by
  have a := Fixed.var (F:=F) (X:=Packet F × ℕ)
  have i := a.fst.fst
  have k := (Fixed.bit o).branch ((i.dec (.num 1)).dec a.snd) a.snd
  have j := (a.fst.snd.fst.snd.get k).fst
  exact ((a.snd.lt i).by_test j (.num 0)).congr (by
    intro x
    cases o <;> by_cases b : x.2 < x.1.1 <;> simp [stamp,b,invertChip,tick,oldRule])

theorem fixed_pitch (o : Bool) :
    Fixed F (fun x : (Packet F × ℕ) × ℕ => pitch o x.1.1 x.2) := by
  have a := Fixed.var (F:=F) (X:=(Packet F × ℕ) × ℕ)
  exact (((a.fst.fst.pair a.snd).seq (fixed_stamp o))).pair
    ((Fixed.int 0).empty.pair ((Fixed.int 0).pair ((Fixed.int 0).pair (Fixed.bit false).empty)))

theorem fixed_slope (o : Bool) :
    Fixed F (fun x : ((Packet F × ℕ) × ℕ) × ℕ => slope o x.1.1.1 x.1.2 x.2) := by
  have a := Fixed.var (F:=F) (X:=((Packet F × ℕ) × ℕ) × ℕ)
  have p := a.fst.fst.fst
  have k := (Fixed.bit o).branch ((p.fst.dec (.num 1)).dec a.fst.snd) a.fst.snd
  have t := (p.snd.fst.snd.get k).fst
  have u := (a.snd.eq t).by_test (Fixed.lit 1) (Fixed.lit 0)
  have r := ((p.snd.snd.get k).get a.snd).sub u
  have v := (Fixed.bit o).branch ((Fixed.lit 0).sub r) r
  have g := (a.fst.snd.lt p.fst).both (a.snd.lt p.snd.fst.fst)
  have s := (a.fst.fst.fst.pair a.fst.snd).seq (fixed_stamp o)
  have e := (a.snd.eq s).by_test (Fixed.lit 1) (Fixed.lit 0)
  refine ((g.branch v (.lit 0)).add e).congr ?_
  rintro ⟨⟨⟨κ,m⟩,k⟩,i⟩
  unfold slope
  congr 1
  by_cases b : k < κ.1
  · by_cases h : i < κ.2.1.1
    · have l : κ.1 - 1 - k < κ.1 := by omega
      cases o <;> simp [stamp,b,h,tick,oldRule,invertChip,unit,tab_in,rows,
        rectangle_in _ l h]
    cases o <;> simp [stamp,b,h,tick,oldRule,invertChip,tab]
  simp [stamp,b]

/-! Charge both physical preparation and evaluation of the displacement factors. -/
section
variable {δ : ℝ}

def bill (δ : ℝ) (κ : Packet F) :=
  WideChoice.tariff (9/4+δ) (spanSize κ.1) (κ.2.1.1+spanSize κ.1)

theorem paid_batch (e : 0 < δ) (o : Bool) (q : ι → Packet F) :
    Paid F q (fun i => turned o (q i)) (fun i => bill δ (q i)) := by
  let x := fun i => (q i,spanSize (q i).1)
  let B := fun i => bill δ (q i)
  have h : Dense F (9/4+δ) (fun i => (x i).2) (fun i => (x i).1.2.1.1+(x i).2) :=
    ⟨square_product F _ e,by linarith,fun i => (Nat.zero_le _).trans_lt (span_lt _),
      fun i => Nat.le_add_left _ _⟩
  have b : Budget B := h.limit
  have s : Paid F q (fun i => spanSize (q i).1) B := by
    obtain ⟨C,p⟩ := size_code F (by decide : 1 < 2) 2
    have v := Fixed.var (F:=F) (X:=Packet F)
    have g := (v.fst.inc (.num 1)).paid q b
    refine g.seq (Paid.fst (Paid.fst (p.paid _ (C*2) ?_)))
    intro i
    have u : (↑(q i).1 : ℝ) + 1 ≤ B i := by
      refine le_trans ?_ (h.panel i).1
      exact_mod_cast (show (q i).1 + 1 ≤ (x i).2 from span_lt (q i).1)
    push_cast
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith [b i]) (by positivity)
  have a := Fixed.var (F:=F) (X:=Packet F × ℕ)
  have r := a.fst.snd.fst.fst.inc a.snd
  have g := (Fixed.num (F:=F) (X:=Packet F × ℕ) 0).pair ((Fixed.int 0).empty.pair
    ((Fixed.int 0).pair ((Fixed.int 0).pair (Fixed.bit false).empty)))
  exact (Paid.input.pair s).seq ((a.snd.paid x b).pair (((r.paid x b).pair
    (a.snd.payTab g (fixed_pitch o) x b (fun i => (h.panel i).1))).pair
    (a.snd.payRect r (fixed_slope o) x b h.panel)))

theorem paid_factor (e : 0 < δ) (o : Bool) (q : ι → Packet F) :
    Paid F q (fun i => factor o (q i)) (fun i => bill δ (q i)) := by
  have w := paid_batch e o q
  exact w.fst.pair (w.seq
    (paid true (square_product F _ e) (by linarith) (fun i => turned o (q i))
      (fun i => (Nat.zero_le _).trans_lt (span_lt _)) (fun i => Nat.le_add_left _ _)))

/-! Two rectangular products give all required rows of a congruence. Output addresses may be prescribed independently of the original row mask. -/
namespace Passage
variable {C : Matrix (Fin n) (Fin n) F} {γ : Fin n → Bool}
  {b : Flip.Board F} {a : Ids} {i l : Fin n} {q : ℕ}

abbrev Feed (F : Type) := (Factors F × Flip.Board F) × Ids

def size (x : Feed F) := x.1.1.1 + x.2.1
def width (x : Feed F) := x.1.2.1 + size x

def lay (x : Feed F) : Job F :=
  ((size x,x.1.1.1),rectangle (size x) x.1.1.1
      (fun p k => x.1.1.2.2.1 k (x.2.2 p)),
    rectangle x.1.1.1 (width x) (fun k j =>
      Flip.cell x.1.2 (x.1.1.2.1 k).1 j))

def send (x : Feed F) : Grid F :=
  let y := wide (lay x) (width x)
  rectangle (size x) (width x) (fun p j => Flip.cell x.1.2 (x.2.2 p) j + y p j)

def catchJob (x : Feed F) (g : Grid F) : Job F :=
  ((size x,x.1.1.1),rectangle (size x) x.1.1.1 (fun p k => g p (x.1.1.2.1 k).1),
    rectangle x.1.1.1 (width x) x.1.1.2.2.1)

def finish (x : Feed F) : Grid F :=
  let g := send x
  let y := wide (catchJob x g) (width x)
  rectangle (size x) (width x) (fun p j => g p j + y p j)

def rowsOut (x : Feed F) := Flip.writeRows x.2.2 (finish x) x.2.1

theorem left_eq (h : Press n u E) (d : Flip.Encodes b C γ)
    (p : q < a.1) (f : a.2 q = i.val) (l : Fin n) :
    send ((u,b),a) q l.val = (E (axis F i) ᵥ* C) l := by
  have r : q < size ((u,b),a) := lt_of_lt_of_le p (Nat.le_add_left ..)
  have t : l.val < width ((u,b),a) :=
    lt_of_lt_of_le (l.isLt.trans_eq d.size.symm) (Nat.le_add_right ..)
  simp only [send,lay,wide,rectangle_in _ r t,dot,f,d.read,vecMul]
  rw [dotProduct_comm,h.dot]
  refine congrArg (_+·) (sum_congr rfl fun k _ => ?_)
  rw [rectangle_in _ r k.isLt,rectangle_in _ k.isLt t,mul_comm,f]
  exact congrArg (· * _) (d.read (h.addr k) l)

theorem both_eq (h : Press n u E) (d : Flip.Encodes b C γ)
    (p : q < a.1) (f : a.2 q = i.val) (l : Fin n) :
    finish ((u,b),a) q l.val = E (axis F i) ⬝ᵥ C *ᵥ E (axis F l) := by
  have r : q < size ((u,b),a) := lt_of_lt_of_le p (Nat.le_add_left ..)
  have t : l.val < width ((u,b),a) :=
    lt_of_lt_of_le (l.isLt.trans_eq d.size.symm) (Nat.le_add_right ..)
  simp only [finish,catchJob,wide,rectangle_in _ r t,dot,dotProduct_mulVec,h.dot]
  rw [left_eq h d p f]
  refine congrArg (_+·) (sum_congr rfl fun k _ => ?_)
  rw [rectangle_in _ r k.isLt,rectangle_in _ k.isLt t]
  exact congrArg (· * _) (left_eq h d p f (h.addr k))

theorem out (h : Press n u E) (d : Flip.Encodes b C γ)
    {mask : Mem Bool} (l : Fin n) (g : Lists mask n a) (f : mask i.val = true) :
    rowsOut ((u,b),a) i.val l.val = E (axis F i) ⬝ᵥ C *ᵥ E (axis F l) := by
  obtain ⟨k,p,e⟩ := g.all _ i.isLt f
  have r := Flip.writes (finish ((u,b),a)) g.inject k p
  rw [e] at r
  exact (congrFun r _).trans (both_eq h d p e l)

/-! The first product pays for one read from the reflected matrix per operand cell. -/
def labor (δ : ℝ) (x : Feed F) :=
  WideChoice.tariff (9/4+δ) (size x) (width x)

theorem fixed_size : Fixed F (size (F:=F)) := by
  have a := Fixed.var (F:=F) (X:=Feed F)
  exact a.fst.fst.fst.inc a.snd.fst

theorem fixed_width : Fixed F (width (F:=F)) := by
  have a := Fixed.var (F:=F) (X:=Feed F)
  exact a.fst.snd.fst.inc fixed_size

theorem dense (e : 0 < δ) (x : ι → Feed F) (p : ∀ i, 0 < size (x i)) :
    Dense F (9/4+δ) (fun i => size (x i)) (fun i => width (x i)) :=
  ⟨square_product F _ e,by linarith,p,fun i => Nat.le_add_left _ _⟩

theorem paid_read (e : 0 < δ) (x : ι → Feed F) (p : ∀ i, 0 < size (x i)) :
    Paid F x (fun i => send (x i)) (fun i => labor δ (x i)) := by
  have h := dense e x p
  have b : Budget (fun i => labor δ (x i)) := h.limit
  have y := Fixed.var (F:=F) (X:=Feed F)
  have z := Fixed.var (F:=F) (X:=(Feed F × ℕ) × ℕ)
  have a := z.fst.fst
  have c := y.fst.fst.fst
  have l := fixed_size.payRect c
    ((a.fst.fst.snd.snd.fst.get z.snd).get (a.snd.snd.get z.fst.snd)) x b
    (fun i => WideChoice.box (p i) ((p i).trans_le (h.box i)) h.gt.le le_rfl
      ((Nat.le_add_right _ _).trans (h.box i)))
  have m := c.payRect fixed_width
    (Flip.fixed_cell a.fst.snd (a.fst.fst.snd.fst.get z.fst.snd).fst z.snd) x b
    (fun i => WideChoice.box (p i) ((p i).trans_le (h.box i)) h.gt.le
      (Nat.le_add_right _ _) le_rfl)
  have r := ((((fixed_size.paid x b).pair (c.paid x b)).pair (l.pair m)).pair
    (fixed_width.paid x b)).seq (WideChoice.multiply h.prod h.gt.le
      (fun i => lay (x i)) _ p h.box (fun i => Nat.le_add_right _ _))
  have t := Fixed.var (F:=F) (X:=((Feed F × Grid F) × ℕ) × ℕ)
  have u := t.fst.fst.fst
  have g := (Flip.fixed_cell u.fst.snd (u.snd.snd.get t.fst.snd) t.snd).add
    ((t.fst.fst.snd.get t.fst.snd).get t.snd)
  exact (Paid.input.pair r).seq ((Fixed.left.seq fixed_size).payRect
    (Fixed.left.seq fixed_width) g _ b h.panel)

/-! The second product and indexed writes complete a paid congruence on any prescribed rows. -/
theorem paid_finish (e : 0 < δ) (x : ι → Feed F) (p : ∀ i, 0 < size (x i)) :
    Paid F x (fun i => finish (x i)) (fun i => labor δ (x i)) := by
  have h := dense e x p
  have b : Budget (fun i => labor δ (x i)) := h.limit
  have v := paid_read e x p
  have y := Fixed.var (F:=F) (X:=Feed F)
  have z := Fixed.var (F:=F) (X:=(Feed F × ℕ) × ℕ)
  have a := z.fst.fst
  have c := y.fst.fst.fst
  have t := Fixed.var (F:=F) (X:=((Feed F × Grid F) × ℕ) × ℕ)
  have u := t.fst.fst
  have l := (Paid.input.pair v).seq ((Fixed.left.seq fixed_size).payRect
    (Fixed.left.seq c)
    ((u.snd.get t.fst.snd).get (u.fst.fst.fst.snd.fst.get t.snd).fst) _ b
    (fun i => WideChoice.box (p i) ((p i).trans_le (h.box i)) h.gt.le le_rfl
      ((Nat.le_add_right _ _).trans (h.box i))))
  have m := c.payRect fixed_width
    ((a.fst.fst.snd.snd.fst.get z.fst.snd).get z.snd) x b
    (fun i => WideChoice.box (p i) ((p i).trans_le (h.box i)) h.gt.le
      (Nat.le_add_right _ _) le_rfl)
  have r := ((((fixed_size.paid x b).pair (c.paid x b)).pair (l.pair m)).pair
    (fixed_width.paid x b)).seq (WideChoice.multiply h.prod h.gt.le
      (fun i => catchJob (x i) (send (x i))) _ p h.box (fun i => Nat.le_add_right _ _))
  have s := Fixed.var (F:=F) (X:=((Feed F × Grid F × Grid F) × ℕ) × ℕ)
  have g := ((s.fst.fst.snd.fst.get s.fst.snd).get s.snd).add
    ((s.fst.fst.snd.snd.get s.fst.snd).get s.snd)
  exact (Paid.input.pair (v.pair r)).seq ((Fixed.left.seq fixed_size).payRect
    (Fixed.left.seq fixed_width) g _ b h.panel)

theorem paid_out (e : 0 < δ) (x : ι → Feed F) (p : ∀ i, 0 < size (x i)) :
    Paid F x (fun i => rowsOut (x i)) (fun i => labor δ (x i)) := by
  have h := dense e x p
  have b : Budget (fun i => labor δ (x i)) := h.limit
  exact (Paid.input.snd.pair (paid_finish e x p)).seq (Flip.paid_write _ b
    (fun i => (Nat.cast_le.mpr (Nat.le_add_left _ _)).trans (h.panel i).1))

end Passage

end

end

end NR53.Replace
