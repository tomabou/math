import NR53.ReplaceMap
import NR53.ReplaceApply
import NR53.ReplaceFork
import NR53.Charge

/-! The two orientations combine different rows of the two reports. The orientation is fixed when the program is compiled. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Replace
open Matrix Finset Elim

section
variable {F : Type} [Field F] {X : Type} {I : Type*} {n t i b d : ℕ}
variable [DecidableEq F] {s : ℝ} {a : I → X} {p q : I → ℕ}
  {Z : I → Grid F} {u v : I → Report F}

theorem shift_paid (old : Bool) (h : Dense F s p q) (hp : Paid F a p (WideChoice.invoice s p q))
    (hq : Paid F a q (WideChoice.invoice s p q)) (hz : Paid F a Z (WideChoice.invoice s p q))
    (hu : Paid F a u (WideChoice.invoice s p q)) :
    Paid F a (fun i => shift old (p i) (q i) (Z i) (u i)) (WideChoice.invoice s p q) := by
  have x := Fixed.var (F:=F) (X:=ℕ × Grid F)
  have y := Fixed.var (F:=F) (X:=(ℕ × Grid F) × ℕ)
  have B : Paid F a (fun i => lower (p i) (Z i)) (WideChoice.invoice s p q) :=
    (hp.pair hz).seq (x.fst.payTab (Fixed.lit 0).empty
      (y.fst.snd.get (y.fst.fst.inc y.snd)) _ h.limit (fun i => (h.corner i).1))
  cases old
  · exact apply_paid h hp hq B hu
  · exact B

theorem merge_paid (old : Bool) (h : Dense F s p q) (hp : Paid F a p (WideChoice.invoice s p q))
    (hq : Paid F a q (WideChoice.invoice s p q)) (hu : Paid F a u (WideChoice.invoice s p q))
    (hv : Paid F a v (WideChoice.invoice s p q)) :
    Paid F a (fun i => merge old (p i) (q i) (u i) (v i)) (WideChoice.invoice s p q) := by
  have e := fun i => (h.corner i).1
  have A := append_paid h.limit e ((Fixed.num 0).pair (Fixed.lit 0).empty) hp hu.fst hv.fst
  have B := fun {l r : I → Grid F} (hl : Paid F a l (WideChoice.invoice s p q)) (hr : Paid F a r (WideChoice.invoice s p q)) =>
    append_paid h.limit e (Fixed.lit 0).empty hp hl hr
  cases old
  · exact A.pair ((B (apply_paid h hp hq hu.snd.fst hv) hv.snd.fst).pair
      (B hu.snd.snd hv.snd.snd))
  · exact A.pair ((B hu.snd.fst (apply_paid h hp hq hv.snd.fst hu)).pair
      (B hu.snd.snd (apply_paid h hp hq hv.snd.snd hu)))

end

/-! The split computes the shifted targets only in the adaptive orientation. -/
section
variable {F : Type} [Field F] {X : Type} {I : Type*}
variable [DecidableEq F] {s : ℝ}
namespace Table
variable {A : Table F X I}

abbrev Node (A : Table F X I) := {x : A.Job // 0 < x.d}
abbrev Tip (A : Table F X I) := {x : A.Job // x.d = 0}

theorem base (hs : 2 < s) (c : A.Calls) :
    Paid F (fun x : A.Tip => x.val.arg)
      (fun x => x.val.result) (fun x => x.val.time s) := by
  have h : Budget (fun x : A.Tip => x.val.time s) := fun x => x.val.low hs.le
  have v := Fixed.var (F:=F) (X:=Args F X)
  have y := v.snd.snd.snd
  let f := fun x : A.Tip => (x.val.i,x.val.b,x.val.Z 0)
  have u := (y.fst.pair (v.snd.snd.fst.pair (y.snd.get (.num 0)))).paid
    (fun x : A.Tip => x.val.arg) h
  have q := (Paid.pull c f).mono (U:=fun x : A.Tip => x.val.time s) (by
    intro x
    simp [f,Job.time,Job.n,x.property,WideChoice.line])
  have w := u.seq q
  refine ((w.thenFixed Fixed.var.empty h).pair
    ((w.snd.thenFixed Fixed.var.empty h).pair
      ((y.snd.get (.num 0)).empty.paid _ h))).congr ?_
  intro x
  simp only [Job.result,x.property,run,single,f,Job.arg]

theorem first (hs : 2 < s) :
    Paid F (fun x : A.Node => x.val.arg)
      (fun x => x.val.left.arg) (fun x => x.val.time s) := by
  have v := Fixed.var (F:=F) (X:=Args F X)
  apply (((v.fst.quot (.num 2)).pair v.snd).paid (fun x : A.Node => x.val.arg)
    (fun x => x.val.low hs.le)).congr
  intro x
  simp only [Job.arg,x.val.half_eq x.property]
  rfl

theorem second (P : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 < s) :
    Paid F (fun x : A.Node => (x.val.arg,x.val.left.result))
      (fun x => x.val.right.arg) (fun x => x.val.time s) := by
  let p := fun x : A.Node => x.val.half
  let q := fun x : A.Node => A.t x.val.i
  have h : Dense F s p q :=
    ⟨P,hs,fun x => x.val.hpos,fun x => x.val.half_le.trans x.val.fit⟩
  have y := Paid.input (F:=F) (a:=fun x : A.Node => (x.val.arg,x.val.left.result))
    (T:=WideChoice.invoice s p q)
  have a := y.fst.snd
  have r : Paid F (fun x : A.Node => (x.val.arg,x.val.left.result)) p (WideChoice.invoice s p q) :=
    (y.fst.fst.thenFixed (Fixed.var.quot (.num 2)) h.limit).congr
      (fun x => x.val.half_eq x.property)
  have z := shift_paid A.old h r a.fst a.snd.snd.snd y.snd
  have k := (a.snd.fst.pair r).thenFixed (Fixed.left.inc Fixed.right) h.limit
  exact (r.pair (a.fst.pair (k.pair (a.snd.snd.fst.pair z)))).mono
    (fun x => WideChoice.unit_mono x.val.half_le hs.le)

theorem last (P : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 < s) :
    Paid F (fun x : A.Node => ((x.val.arg,x.val.left.result),x.val.right.result))
      (fun x => x.val.result) (fun x => x.val.time s) := by
  let p := fun x : A.Node => x.val.half
  let q := fun x : A.Node => A.t x.val.i
  have h : Dense F s p q :=
    ⟨P,hs,fun x => x.val.hpos,fun x => x.val.half_le.trans x.val.fit⟩
  let X₀ := fun x : A.Node => ((x.val.arg,x.val.left.result),x.val.right.result)
  have y := Paid.input (F:=F) (a:=X₀) (T:=WideChoice.invoice s p q)
  have r : Paid F X₀ p (WideChoice.invoice s p q) :=
    (y.fst.fst.fst.thenFixed (Fixed.var.quot (.num 2)) h.limit).congr
      (fun x => x.val.half_eq x.property)
  exact ((merge_paid A.old h r y.fst.fst.snd.fst y.fst.snd y.snd).mono
    (U:=fun x => x.val.time s) (fun x => WideChoice.unit_mono x.val.half_le hs.le)).congr
    (fun x => (x.val.at_node x.property).symm)

theorem compiled (P : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 < s) (c : A.Calls) :
    Paid F (fun x : A.Job => (x.arg,x.d)) Job.result (fun x => x.time s) := by
  have z := Fixed.lit (X:=Args F X) (0:F)
  have v := ((Fixed.num 0).pair z.empty).empty.pair (z.empty.empty.pair z.empty.empty)
  refine (A.tree s).implement (Elim.Instance.ratio (WideChoice.slope_gt hs))
    (fun x => x.low hs.le) v ?_ (fun x h => x.split s h)
    (base hs c) (first hs) (second P hs) (last P hs)
  intro x h
  exact ⟨Nat.sub_add_cancel h,Nat.sub_add_cancel h⟩

end Table
end

/-! At every index the program reports both the chosen update and the requested column in the sequential state immediately before the update. -/
section
variable {F : Type} [Field F] {X : Type} {I : Type*} {n t i b d : ℕ}
variable {old : Bool} {f : Rule F} {V Z : Grid F}

theorem correct (e : ∀ j z, Pad t (f j z).2)
    (h : Start old f V Z (2^d) t b) :
    Finish old f V (2^d) t b (run old f t d b Z) := by
  induction d generalizing b Z with
  | zero =>
    rw [pow_zero,run]
    rw [pow_zero] at h
    have l := h.eq 0 (by decide)
    simp only [Nat.add_zero] at l
    refine ⟨fun _ _ => ⟨e _ _,h.pad 0 (by decide)⟩,?_,?_,?_⟩
    · simp [seq,l,chip,transform,single]
    · intro j hj
      obtain rfl : j = 0 := by omega
      simp [single,l,action]
    · intro j hj
      obtain rfl : j = 0 := by omega
      cases old <;> simp [output,single,l,adjust]
  | succ d ih =>
    rw [run,pow_succ,mul_two]
    rw [pow_succ,mul_two] at h
    have l := ih (Z:=Z) (b:=b) ⟨fun i r => h.pad i (by omega),fun i r => h.eq i (by omega)⟩
    exact combine l (ih (start_right h l))

def Answers (old : Bool) (f : Rule F) (V : Grid F) (n : ℕ) (u : Report F) : Prop :=
  ∀ i < n, u.1 i = action old f V i ∧ u.2.2 i = seq old f V i (V i)

theorem answers (e : ∀ j z, Pad t (f j z).2)
    (p : ∀ j, j<2^d → Pad t (V j)) :
    Answers old f V (2^d) (run old f t d 0 V) := by
  have h : Start old f V V (2^d) t 0 := ⟨p,fun j _ => by simp [adjust,seq]⟩
  have g := correct e h
  intro i hi
  constructor
  · simpa only [zero_add] using g.records i hi
  · simpa [seq,output] using g.values i hi

end

/-! A packet with an arbitrary positive number of changes. Dummy changes take place only after the last requested output. -/
section
variable {F : Type} [Field F] {X : Type} {I : Type*}
variable [DecidableEq F] {s : ℝ}
namespace Table
variable {A : Table F X I}
variable (A : Table F X I) (n : I → ℕ) (V : I → Grid F)

def larger : Table F X I := { A with t := fun i => 2*A.t i }

def start (i : I) := (n i,A.t i,A.raw i,V i)

def result (i : I) := run A.old (A.rule i) (2*A.t i) (Nat.clog 2 (n i)) 0 (V i)

omit [DecidableEq F] in
theorem exact_at (u : ∀ i j z, Pad (A.t i) (A.rule i j z).2)
    (p : ∀ i j, Pad (A.t i) (V i j)) (i : I) :
    Answers A.old (A.rule i) (V i) (n i) (A.result n V i) := by
  intro j hj
  apply answers (d:=Nat.clog 2 (n i)) (t:=2*A.t i) _ _ j
  · exact hj.trans_le (Nat.le_pow_clog (by decide) _)
  · exact fun k z a l => u i k z a (by omega)
  · exact fun k _ a l => p i k a (by omega)

variable {A n}
theorem paid (h : Dense F s n A.t) (c : A.Calls) :
    Paid F (A.start n V) (A.result n V) (WideChoice.invoice s n A.t) := by
  let r : I → A.larger.Job := fun i => ⟨i,Nat.clog 2 (n i),0,V i,
    (pad_side (by decide : 1 < 2) (h.pos i)).trans (Nat.mul_le_mul_left 2 (h.box i))⟩
  have q : A.larger.Calls := by
    apply (show Paid F _ _ _ from c).mono
    intro i
    change (A.t i.1:ℝ) ≤ ((2*A.t i.1:ℕ):ℝ)
    push_cast
    linarith
  have y := Paid.input (F:=F) (a:=A.start n V) (T:=WideChoice.invoice s n A.t)
  obtain ⟨C,p⟩ := size_code F (by decide : 1 < 2) 2
  have d : Paid F (A.start n V) (fun i => sizesFor 2 2 (n i)) (WideChoice.invoice s n A.t) := by
    refine y.fst.seq (p.paid n (C*2) ?_)
    intro i
    have m := (h.corner i).1
    have e := h.limit i
    push_cast
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have a : Paid F (A.start n V) (fun i => ((r i).arg,(r i).d)) (WideChoice.invoice s n A.t) :=
    (d.fst.fst.pair ((y.snd.fst.thenFixed ((Fixed.num 2).times Fixed.var) h.limit).pair
      (((Fixed.num 0).paid _ h.limit).pair y.snd.snd))).pair d.snd
  refine a.seq (((compiled h.prod h.gt q).pull r).grow ⌈(2:ℝ)^(s+1)⌉₊ ?_)
  intro i
  have l := WideChoice.up s h.gt.le (pad_side (by decide : 1 < 2) (h.pos i))
    (le_refl (2*A.t i))
  exact l.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _)
    (zero_le_one.trans (h.limit i)))

end Table
end

end NR53.Replace
