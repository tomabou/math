import NR53.WideLabPhysicalRun
import NR53.WideLabReadCost
import NR53.WideLabSurvey
import NR53.WideLabDirectory
import NR53.WideLabReceipt
import NR53.WideLabSeed

/-! Exact reconstruction for an arbitrary number of events. Every entry, including cells below the last saved height, is accounted for by the history invariant. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Archive.Wide
section
open Finset Phys.Uncut
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
variable {i j k l n t σ : ℕ} {G G₀ Z : Mem (Pile F)}

section
variable {u m h : ℕ} {q : Times} {z : Mem (Data F)} {g g₀ g' : Pile F}
  {p : Path F} {a : Rows F}
variable {A : Mem (Event F)} {e : Event F}
variable {x : Cabinet F} {prev : Mem Bool}
variable {c : Cursor F} {d : Directory F} {s : Survey F} {C : Mem (Cursor F)} {b : Block F}
variable {info : Mem (ℕ × ℕ)}

theorem Realized.covered (r : Realized A x n m info) (a : Origin n x)
    (d : Timed x m) (l : i < n) (e : σ ≤ m) :
    Covered A n m σ i (hopBack^[σ] x) (incoming x σ)
      (offices A (directory A n m) (thin x).2 σ i) ((thin x).2 i) := by
  induction σ with
  | zero => exact ⟨rfl,fun _ => rfl,fun h => by simp [incoming] at h⟩
  | succ σ ih =>
    obtain ⟨p,y⟩ := a.at_event d e
    rw [offices_step,Function.iterate_succ_apply']
    exact (ih (Nat.le_of_lt e)).next (r.steps σ e) p e l (y i l)

theorem Realized.last (r : Realized A x n m info) (a : Origin n x)
    (d : Timed x m) (l : i < n) :
    let y := issueReceipt ((n,m),A,(thin x).2,info)
    Closed A n m (2*m+2) i ((thin x).2 i) ((thin (hopBack^[m] x)).2 i)
      (y.2.1.1.2.2 i,y.2.2.2 i) := by
  have b := (r.covered a d l le_rfl).current_ok le_rfl (r.rest i l)
  simp only [issueReceipt,finish,tab_in _ _ l,pass_survey]
  exact b

theorem Realized.safe (r : Realized A x n m info) (a : Origin n x)
    (d : Timed x m) (c : Clean n (thin x).2)
    (u : Unused n (thin (hopBack^[m] x)).2) :
    Safe (issueReceipt ((n,m),A,(thin x).2,info)) (fun _ => true) (thin (hopBack^[m] x)).2 :=
  ⟨fun _ l => (r.last a d l).2,c,u,fun _ l => (r.last a d l).1⟩

theorem Realized.safe_positive (r : Realized A x n m info) (a : Origin n x)
    (d : Timed x m) (c : Clean n (thin x).2) (p : 0 < m) :
    Safe (issueReceipt ((n,m),A,(thin x).2,info)) (fun _ => true) (thin (hopBack^[m] x)).2 :=
  r.safe a d c (a.unused_end d p)

end

/-! A closure appends at most two path entries. In a cold transition only the supplied length and height are copied, retaining the original backing handle. -/
section
variable {S : X → Survey F} {B : X → Block F} {D : X → Directory F}
  {P : X → Path F} {H : X → Pile F} {W : X → Foot F} {L K J : X → ℕ}
  {C : X → Cursor F} {M : X → ℕ × ℕ} {E : X → Event F} {Z₀ : X → Mem (Pile F)}

theorem fixed_coefficient (b : Fixed F B) :
    Fixed F (fun x => coefficient (B x)) := by
  have z : Fixed F (fun _ : X => empty F) :=
    fixed_nil ((Fixed.num 0).pair ((Fixed.lit 0).pair (.lit 0)))
  exact b.snd.snd.snd.pair (fixed_update z (.num 0) b.snd.snd.fst).fst

theorem fixed_single (w : Fixed F W) (s : Fixed F S) (b : Fixed F B) :
    Fixed F (fun x => single (W x) (B x) (segment (S x) (B x))) := by
  have r := (fixed_record s b (.num 0)).snd.pair (.num 1)
  exact ((fixed_leading w s b).pair w.snd).pair (b.fst.fst.pair (r.pair (fixed_coefficient b)))

theorem fixed_shared (w : Fixed F W) (s : Fixed F S) (b : Fixed F B)
    (j : Fixed F J) (r : Fixed F K) :
    Fixed F (fun x => shared (W x) (J x) (B x) (segment (S x) (B x)) (K x)) := by
  have v := (Fixed.num 0).pair (fixed_initialSum w s b j)
  exact v.pair (b.fst.snd.pair ((r.pair (fixed_count s b)).pair ((Fixed.num 0).pair (.num 0))))

theorem fixed_gather (s : Fixed F S) (b : Fixed F B) (j : Fixed F J)
    (r : Fixed F K) (h : Fixed F H) (p : Fixed F P) :
    Fixed F (fun x => gather (H x) (J x) (B x) (segment (S x) (B x)) (K x) (P x)) := by
  have n := fixed_count s b
  have w := fixed_foot h
  have l := h.snd.fst
  have a := fixed_snoc p (l.pair ((l.inc (.num 1)).pair (fixed_single w s b)))
  have y := fixed_snoc a (l.pair ((l.inc n).pair (fixed_shared w s b j r)))
  exact (n.eq (.num 0)).by_test p y

theorem fixed_close (d : Fixed F D) (s : Fixed F S) (j : Fixed F J) (c : Fixed F C) :
    Fixed F (fun x => close (D x) (S x) (J x) (C x)) := by
  have b := c.snd.fst
  have r := (d.fst.snd.get b.fst.snd).fst.inc b.snd.fst.snd
  have h := c.snd.snd.snd
  exact (fixed_gather s b j r h c.snd.snd.fst).pair (fixed_peek d s h b j)

theorem fixed_current (d : Fixed F D) (s : Fixed F S) (h : Fixed F H)
    (m : Fixed F M) (j : Fixed F J) (c : Fixed F C) :
    Fixed F (fun x => current (D x) (S x) (H x) (M x) (J x) (C x)) :=
  c.fst.branch (fixed_close d s j c) (fixed_noPath.pair (m.fst.pair (m.snd.pair h.snd.snd)))

end

/-! The time used for an event consists of the scan of its mentions, the write of its source handle, and a constant number of scalar updates. -/
section
variable {u m h : ℕ} {q : Times} {z : Mem (Data F)} {g g₀ g' : Pile F}
  {p : Path F} {a : Rows F}
variable {A : Mem (Event F)} {e : Event F}

theorem fixed_beginSurvey : Fixed F (fun _ : X => beginSurvey F) := by
  have w := Fixed.num (F:=F) (X:=X) 0
  have v := fixed_nil (w.pair ((Fixed.lit 0).pair (.lit 0)))
  exact (w.pair (fixed_nil (w.pair w)).empty).pair (v.pair fixed_unused.empty)

theorem fixed_mark {u : X → Event F} {j : X → ℕ} (v : Fixed F u) (w : Fixed F j) :
    Fixed F (fun x => mark (u x) (j x)) := by
  have y := v.snd.snd.get w
  have h := (v.fst.snd.snd.fst.get y.snd.fst).eq y.snd.snd.fst
  have c := y.snd.snd.snd.fst.isZero.by_test (.bit false) (.bit true)
  exact (y.fst.branch (h.by_test c (.bit true)) (.bit false)).pair y.snd.snd.fst

abbrev Input (F : Type) := Survey F × ℕ × Event F

theorem record_paid (x : I → Input F) (b : Budget T)
    (l : ∀ i, ((x i).2.2.2.1:ℝ) ≤ T i) :
    Paid F x (fun i => recordEvent (x i).1 (x i).2.1 (x i).2.2) T := by
  have y := Fixed.var (F:=F) (X:=Input F)
  have u := Fixed.var (F:=F) (X:=Input F × ℕ)
  have f := u.fst.fst.fst
  have p := pay_paint (g:=fun z => mark z.2.2)
    (y:=fun z i => snoc (z.1.1.2 i) (z.1.1.1,z.2.1)) y.fst.fst.snd
    (fixed_snoc (f.snd.get u.snd) (f.fst.pair u.fst.snd.fst))
    (fixed_mark u.fst.snd.snd u.snd) y.snd.snd.snd.fst x b l
  have v := Fixed.var (F:=F) (X:=(Input F × ℕ) × Deltas F)
  have a := (v.fst.fst.snd.snd.snd.snd.get v.fst.snd).snd.snd.snd.fst
  have d := y.snd.snd.snd.fst.payScan y.fst.snd.fst
    (fixed_snoc v.snd ((Fixed.num 0).pair (a.pair a))) x b l
  have z := y.fst.snd.snd.put y.snd.fst y.snd.snd.fst.snd
  exact (((y.fst.fst.fst.inc y.snd.snd.fst.fst).paid x b).pair p).pair (d.pair (z.paid x b))

theorem one_event (e : Event F) : (1:ℝ) ≤ costOf e := by
  rw [costOf,Nat.cast_add,Nat.cast_one]
  exact le_add_of_nonneg_left (Nat.cast_nonneg _)

theorem event_work (e : Event F) : (e.2.1:ℝ) ≤ costOf e :=
  Nat.cast_le.mpr (Nat.le_succ _)

abbrev Tape (F : Type) := Mem (Event F) × ℕ

theorem survey_paid (x : I → Tape F) (b : Budget T)
    (l : ∀ i, (recordCost (x i).1 (x i).2:ℝ) ≤ T i) :
    Paid F x (fun i => survey (x i).1 (x i).2) T := by
  let U := fun i j => (costOf ((x i).1 j):ℝ)
  let len := fun i => (x i).2
  refine Paid.amortized (n:=len) (s:=fun i => survey (x i).1) (U:=U)
    b (fun i j _ => one_event _) 1 ?_ Paid.input.snd (fixed_beginSurvey.paid x b) ?_
  · intro i
    simpa only [U,len,Nat.cast_one,one_mul,recordCost,Nat.cast_sum] using l i
  have y := Fixed.var (F:=F) (X:=(Tape F × ℕ) × Survey F)
  have a : Budget (fun i : Tick len => U i.1 i.2.val) := fun _ => one_event _
  have v := y.snd.pair (y.fst.snd.pair (y.fst.fst.fst.get y.fst.snd))
  exact (v.paid _ a).seq (record_paid _ a (fun _ => event_work _))

end

/-! A mention reads its event and axis handles and writes at most one cursor. The scan iterates once per supplied mention. -/
section
variable {S : X → Survey F} {B : X → Block F} {D : X → Directory F}
  {P : X → Path F} {H : X → Pile F} {W : X → Foot F} {L K J : X → ℕ}
  {C : X → Cursor F} {M : X → ℕ × ℕ} {E : X → Event F} {Z₀ : X → Mem (Pile F)}

theorem fixed_idle : Fixed F (fun _ : X => idle F) := by
  have z := Fixed.num (F:=F) (X:=X) 0
  have b := (z.pair z).pair ((z.pair z).pair ((Fixed.lit 0).pair z))
  exact (Fixed.bit false).pair (b.pair (fixed_noPath.pair blank_cost))

theorem fixed_startBlock (s : Fixed F S) (e : Fixed F E) (k : Fixed F K) :
    Fixed F (fun x => startBlock (S x) (E x) (K x)) := by
  have u := e.snd.snd.get k
  have p := u.snd.snd.fst
  have a := (e.fst.snd.snd.fst.get u.snd.fst).pair p
  have q := s.fst.fst.pair (s.fst.snd.get p).fst
  exact a.pair (q.pair (u.snd.snd.snd.fst.pair (s.snd.fst.fst.inc k)))

variable {U V : X → Mem (Cursor F)}

theorem fixed_renew (d : Fixed F D) (s : Fixed F S) (h : Fixed F Z₀)
    (e : Fixed F E) (a : Fixed F U) (k : Fixed F K) :
    Fixed F (fun x => renew (D x) (S x) (Z₀ x) (E x) (U x) (K x)) := by
  have u := e.snd.snd.get k
  have j := u.snd.fst
  have p := fixed_current d s (h.get j) u.snd.snd.snd.snd j (a.get j)
  exact (Fixed.bit true).pair ((fixed_startBlock s e k).pair p)

theorem fixed_send (d : Fixed F D) (s : Fixed F S) (h : Fixed F Z₀)
    (e : Fixed F E) (a : Fixed F U) (k : Fixed F K) (v : Fixed F V) :
    Fixed F (fun x => send (D x) (S x) (Z₀ x) (E x) (U x) (K x) (V x)) := by
  have u := e.snd.snd.get k
  exact u.fst.branch (v.put u.snd.fst (fixed_renew d s h e a k)) v

abbrev ServeArg (F : Type) := Directory F × Survey F × Mem (Pile F) × Event F × Mem (Cursor F)

theorem serve_paid (x : I → ServeArg F) (b : Budget T)
    (l : ∀ i, ((x i).2.2.2.1.2.1:ℝ) ≤ T i) :
    Paid F x (fun i => serve (x i).1 (x i).2.1 (x i).2.2.1 (x i).2.2.2.1 (x i).2.2.2.2) T := by
  have u := Fixed.var (F:=F) (X:=ServeArg F)
  have v := Fixed.var (F:=F) (X:=(ServeArg F × ℕ) × Mem (Cursor F))
  have h := v.fst.fst
  exact u.snd.snd.snd.fst.snd.fst.payScan u.snd.snd.snd.snd
    (fixed_send h.fst h.snd.fst h.snd.snd.fst h.snd.snd.snd.fst h.snd.snd.snd.snd
      v.fst.snd v.snd) x b l

end

/-! The two concatenations charge only written records and their row delimiters. Event numbers are generated by a bounded tabulation. -/
section
variable {u m h : ℕ} {q : Times} {z : Mem (Data F)} {g g₀ g' : Pile F}
  {p : Path F} {a : Rows F}
variable {A : Mem (Event F)} {e : Event F}

def work (A : Mem (Event F)) (n m : ℕ) := ((n + recordCost A m + 1:ℕ):ℝ)

theorem positive_work (A : Mem (Event F)) (n m : ℕ) : 1 ≤ work A n m := by
  simp only [work,Nat.cast_add,Nat.cast_one]
  exact le_add_of_nonneg_left (by positivity)

theorem record_le (A : Mem (Event F)) (n m : ℕ) : (recordCost A m:ℝ) ≤ work A n m :=
  Nat.cast_le.mpr ((Nat.le_add_left _ _).trans (Nat.le_succ _))

theorem width_le (A : Mem (Event F)) (n m : ℕ) : (n:ℝ) ≤ work A n m :=
  Nat.cast_le.mpr ((Nat.le_add_right _ _).trans (Nat.le_succ _))

theorem duration_le (A : Mem (Event F)) (n m : ℕ) : (m:ℝ) ≤ work A n m := by
  have v := (survey_space A m n).2
  exact (Nat.cast_le.mpr ((Nat.le_add_left _ _).trans_eq v)).trans (record_le ..)

theorem volume_le (A : Mem (Event F)) (n m : ℕ) :
    (volume n (survey A m).1.2:ℝ)+n ≤ work A n m := by
  rw [← Nat.cast_add]
  apply Nat.cast_le.mpr
  obtain ⟨l,y⟩ := survey_space A m n
  omega

abbrev Transcript (F : Type) := ℕ × ℕ × Mem (Event F)

theorem directory_paid (x : I → Transcript F) :
    Paid F x (fun i => directory (x i).2.2 (x i).1 (x i).2.1)
      (fun i => work (x i).2.2 (x i).1 (x i).2.1) := by
  have b : Budget (fun i => work (x i).2.2 (x i).1 (x i).2.1) := fun _ => positive_work ..
  have h := Paid.input (F:=F) (a:=x) (T:=fun i => work (x i).2.2 (x i).1 (x i).2.1)
  have u := Fixed.var (F:=F) (X:=Transcript F)
  have s := (h.snd.snd.pair h.snd.fst).seq (survey_paid _ b (fun _ => record_le ..))
  have p := u.snd.fst.payTab ((Fixed.num 0).pair (.num 0))
    ((Fixed.num 0).pair Fixed.right) x b (fun _ => duration_le ..)
  have g := ((h.snd.fst.pair p).pair (s.fst.snd.pair h.fst)).seq
    (pay_join _ b (fun _ => volume_le ..))
  exact g.pair s.snd

end

/-! The second pass replays the same sparse events while storing the axis cursors. The amortized time is linear in the number of stops and mentions. -/
section
variable {S : X → Survey F} {B : X → Block F} {D : X → Directory F}
  {P : X → Path F} {H : X → Pile F} {W : X → Foot F} {L K J : X → ℕ}
  {C : X → Cursor F} {M : X → ℕ × ℕ} {E : X → Event F} {Z₀ : X → Mem (Pile F)}

abbrev PassArg (F : Type) := Tape F × Directory F × Mem (Pile F)

theorem pass_paid (x : I → PassArg F) (b : Budget T)
    (l : ∀ i, (recordCost (x i).1.1 (x i).1.2:ℝ) ≤ T i) :
    Paid F x (fun i => pass (x i).1.1 (x i).2.1 (x i).2.2 (x i).1.2) T := by
  let U := fun i j => (costOf ((x i).1.1 j):ℝ)
  let len := fun i => (x i).1.2
  have p : Fixed F (fun _ : PassArg F => (beginSurvey F,fun _ : ℕ => idle F)) :=
    fixed_beginSurvey.pair fixed_idle.empty
  refine Paid.amortized (n:=len)
    (s:=fun i => pass (x i).1.1 (x i).2.1 (x i).2.2) (U:=U)
    b (fun _ _ _ => one_event _) 1 ?_ Paid.input.fst.snd (p.paid x b) ?_
  · intro i
    simpa only [U,len,Nat.cast_one,one_mul,recordCost,Nat.cast_sum] using l i
  have y := Fixed.var (F:=F) (X:=(PassArg F × ℕ) × Walk F)
  have a : Budget (fun i : Tick len => U i.1 i.2.val) := fun _ => one_event _
  have e := y.fst.fst.fst.fst.get y.fst.snd
  have j := y.snd.fst.pair (y.fst.snd.pair e)
  have d := y.fst.fst.snd
  have k := d.fst.pair (y.snd.fst.pair (d.snd.pair (e.pair y.snd.snd)))
  exact ((j.paid _ a).seq (record_paid _ a (fun _ => event_work _))).pair
    ((k.paid _ a).seq (serve_paid _ a (fun _ => event_work _)))

end

/-! A final fixed-width tabulation emits paths and stack headers. Its two scalar components are read from a cold record only if a cursor has never been activated. -/
section
variable {u m h : ℕ} {q : Times} {z : Mem (Data F)} {g g₀ g' : Pile F}
  {p : Path F} {a : Rows F}
variable {A : Mem (Event F)} {e : Event F}
variable {x : Cabinet F} {prev : Mem Bool}
variable {c : Cursor F} {d : Directory F} {s : Survey F} {C : Mem (Cursor F)} {b : Block F}

abbrev FinishArg (F : Type) :=
  (ℕ × ℕ) × Directory F × Walk F × Mem (Pile F) × Mem (ℕ × ℕ)

theorem finish_paid (x : I → FinishArg F) (b : Budget T)
    (l : ∀ i, ((x i).1.1:ℝ) ≤ T i) :
    Paid F x (fun i => finish (x i).1.1 (x i).1.2 (x i).2.1 (x i).2.2.1
      (x i).2.2.2.1 (x i).2.2.2.2) T := by
  have v := Fixed.var (F:=F) (X:=FinishArg F × ℕ)
  have w := v.fst.snd
  have p := fixed_current w.fst w.snd.fst.fst (w.snd.snd.fst.get v.snd)
    (w.snd.snd.snd.get v.snd) v.snd (w.snd.fst.snd.get v.snd)
  have y := Fixed.var (F:=F) (X:=FinishArg F)
  have k := y.fst.fst.payTab fixed_noPath p.fst x b l
  have r := y.fst.fst.payTab blank_cost p.snd x b l
  have h := (((Fixed.num 2).times y.fst.snd).inc (.num 2)).paid x b
  have u := Paid.input (F:=F) (a:=x) (T:=T)
  have q := u.snd.fst
  have s := h.pair ((q.fst.fst.pair q.snd.fst).pair k)
  exact u.fst.pair ((s.pair q.snd.snd).pair (u.snd.snd.snd.fst.pair r))

def fee (y : Receipt F) := work y.2.1 y.1.1 y.1.2

theorem receipt_paid (x : I → Receipt F) :
    Paid F x (fun i => issueReceipt (x i)) (fun i => fee (x i)) := by
  have b : Budget (fun i => fee (x i)) := fun _ => positive_work ..
  have u := Paid.input (F:=F) (a:=x) (T:=fun i => fee (x i))
  have d := (u.fst.fst.pair (u.fst.snd.pair u.snd.fst)).seq (directory_paid _)
  have y := ((u.snd.fst.pair u.fst.snd).pair (d.pair u.snd.snd.fst)).seq
    (pass_paid _ b (fun _ => record_le ..))
  exact (u.fst.pair (d.pair (y.pair u.snd.snd))).seq (finish_paid _ b (fun _ => width_le ..))

end

end

/-! Every axis and every requested depth are covered. Only slots newly written during this move use the live handle vector. -/
section
open Finset Phys.Uncut Branched.Refill.Fast
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
variable {i j k l n t σ : ℕ} {G G₀ Z : Mem (Pile F)}

section
variable {s : Book F} {r : Mem Bool} {z : Mem (Data F)} {x : Seed F}

def tandem (x : Seed F) (n σ : ℕ) (s : Book F) (Z : Mem (Pile F)) : Twin F :=
  (sealedBoard n σ s (emptyBase x) (paths n s) Z,x.1.1,x.2.1.1.2)

theorem original_empty (e : i < n) :
    original (tandem x n σ s Z).1 i k = clear F (tandem x n σ s Z).1.1.2 := by
  simp only [tandem,original,label_eq,labels,tab_in _ _ e]
  exact ite_eq_right (Nat.not_lt_zero _)

theorem frame_eq (a : Old x n G₀) (b : Catalogue n z σ r s G₀ G) (e : i < n) (k : ℕ) :
    viewFrame (refs n σ s z (emptyBase x) (paths n s) Z) (tandem x n σ s Z) i k =
      (G i).2.2 k := by
  have y := b i e
  have d := y.trace k
  have w : i < (tandem x n σ s Z).1.1.1 := e
  rw [viewFrame,ite_eq_left w]
  have tr := trail_eq n σ s (emptyBase x) Z e y.sorted k
  change part (trail (tandem x n σ s Z).1 i) k = _ at tr
  rw [slot,tr]
  cases u : part (s.2.2 i) k with
  | none =>
    rw [u,Describes] at d
    simp only [original_empty e,clear,lt_self_iff_false,↓reduceIte]
    exact (a.reads i e k).trans d.symm
  | some p =>
    obtain ⟨v,m⟩ := p
    rw [u,Describes] at d
    have l : (select s.2.1 i v m).2.2.2.1 < (tandem x n σ s Z).1.1.2 :=
      (d.1.bound i).1.trans_le (show σ ≤ total n σ s (emptyBase x) (paths n s) by
        unfold total;omega)
    simp only [tandem,d.1.stable (seal_rows n σ s (emptyBase x) (paths n s) Z)] at l ⊢
    rw [ite_eq_left l]
    simp only [load,refs_new (d.1.bound i).1]
    exact d.2.symm

theorem tandem_exact (a : Old x n G₀) (b : Catalogue n z σ r s G₀ G)
    (h : ∀ i < n, Header (Z i) (G i)) (u : Unused n G) :
    lookup (refs n σ s z (emptyBase x) (paths n s) Z) (tandem x n σ s Z) = G := by
  funext i
  by_cases e : i < n
  · refine Prod.ext ?_ (Prod.ext ?_ (funext (frame_eq a b e)))
    · simp only [lookup,tandem,label_eq,labels,tab_in _ _ e,(h i e).len]
    simp only [lookup,tandem,label_eq,labels,tab_in _ _ e,(h i e).height]
  rw [u _ (not_lt.mp e)]
  have v : label (tandem x n σ s Z).1 i = emptyLabel := by
    simp only [tandem,label_eq,labels,tab,ite_eq_right e]
  refine Prod.ext (congrArg (fun q : Label => q.1.1) v)
    (Prod.ext (congrArg (fun q : Label => q.1.2) v) ?_)
  funext k
  change viewFrame _ _ i k = _
  rw [viewFrame,ite_eq_right (show ¬ i < (tandem x n σ s Z).1.1.1 from e)]
  rfl

theorem output (y : Job F) (a : Old y.2 y.1.1.1 y.1.2.2.1) (b : Safe y.1 r G) :
    lookup (borrow (tableAt y)) (saved y) = G := by
  have p : saved y = tandem y.2 y.1.1.1 y.1.1.2 y.1.2.1.1 y.1.2.2.2 :=
    Prod.ext rfl (Prod.ext (static_eq y a) rfl)
  rw [p]
  exact tandem_exact a b.1 b.2.2.2 b.2.2.1

end

/-! Both branches of a suspended read obey the same logarithmic reserve. The old branch uses a strict scalar array, so old reads do not recursively activate another suspension. -/
abbrev Access (F : Type) := (Twin F × ℕ) × ℕ

theorem make_cell (x : I → Access F) (r : I → Mem (Data F))
    (a : ∀ i, FitsBoard (x i).1.1.1)
    (l : ∀ i, Frozen.unit (x i).1.1.2.1 ≤ toll (x i).1.1.1) :
    Makes F r x (fun j => viewFrame (r j) (x j).1.1 (x j).1.2 (x j).2)
      (fun j => toll (x j).1.1.1) := by
  have h : ∀ i, 1 ≤ toll (x i).1.1.1 := fun _ => toll_pos _
  have b := Budget.of_nat h
  have y := Paid.input (F:=F) (a:=x) (T:=fun i => (toll (x i).1.1.1:ℝ))
  have p := ((y.fst.fst.fst.pair y.fst.snd).pair y.snd).seq (pay_slot _ a)
  have u := y.fst.fst.snd
  have q := (((u.fst.pair y.fst.snd).pair y.snd).pair u.snd).seq
    ((pay_previous _).mono (fun i => Nat.cast_le.mpr (l i)))
  have t := (p.snd.snd.snd.fst.pair y.fst.fst.fst.fst.snd).thenFixed
    (Fixed.left.lt Fixed.right) b
  have d := Makes.branch h t (p.feed (make_load _ r h)) (q.makes r)
  have v := (y.fst.snd.pair y.fst.fst.fst.fst.fst).thenFixed (Fixed.left.lt Fixed.right) b
  have m := Makes.fixed ((blank_cost (F:=F)).snd.snd.get (.num 0)) x r h
  exact (Makes.branch h v d m).congr (by intro i;simp only [viewFrame,decide_eq_true_iff];rfl)

theorem make_row (x : I → Twin F × ℕ) (r : I → Mem (Data F))
    (a : ∀ i, FitsBoard (x i).1.1)
    (l : ∀ i, Frozen.unit (x i).1.2.1 ≤ toll (x i).1.1) :
    Makes F r x (fun i => lookup (r i) (x i).1 (x i).2) (fun i => toll (x i).1.1) := by
  have u := Fixed.var (F:=F) (X:=Twin F × ℕ)
  have d := (u.fst.fst.snd.snd.snd.snd.get u.snd).fst
  have h : ∀ i, 1 ≤ toll (x i).1.1 := fun _ => toll_pos _
  exact (Makes.fixed d.fst x r h).pair ((Makes.fixed d.snd x r h).pair
    (Makes.array (f:=fun i => viewFrame (r i) (x i).1 (x i).2) h
      (make_cell _ _ (fun i => a i.1) (fun i => l i.1))))

/-! Publish the exact logical stacks using space linear in the old index and the new segments. The sum of old stack heights does not enter this bill. -/
theorem fixed_emptyBase : Fixed F (emptyBase (F:=F)) := by
  have u := Fixed.var (F:=F) (X:=Seed F)
  have v := (blank_cost (F:=F) (X:=Seed F)).snd.snd.get (.num 0)
  exact (u.snd.snd.fst.pair v.empty).pair ((Fixed.num 0).pair (.num 0)).empty

theorem fixed_merge : Fixed F
    (fun z : SourceTable (Board F) (Data F) × Seed F => merge z.1 z.2) := by
  have u := Fixed.var (F:=F) (X:=SourceTable (Board F) (Data F) × Seed F)
  exact ((u.fst.fst.fst.pair (u.snd.fst.fst.pair u.snd.snd.fst.fst.snd)).pair
    u.fst.fst.snd).pair u.fst.snd

def cost (x : Job F) := ((cells x+1:ℕ):ℝ)

theorem pay_layout (x : I → Job F) :
    Paid F x (fun i => tableAt (x i)) (fun i => cost (x i)) := by
  have h : Budget (fun i => cost (x i)) := Budget.of_nat (fun _ => Nat.succ_pos _)
  have u := Paid.input (F:=F) (a:=x) (T:=fun i => cost (x i))
  have v := u.fst
  have b := u.snd.thenFixed fixed_emptyBase h
  have p := ((fixed_noPath.paid x h).pair (v.snd.fst.fst.snd.snd.pair v.fst.fst)).seq
    (pay_join _ h (fun i => by
      rw [← Nat.cast_add];apply Nat.cast_le.mpr
      dsimp only [cells,newNeed];omega))
  have c : Paid F x (fun i => packing (x i)) (fun i => cost (x i)) :=
    v.fst.pair (v.snd.fst.pair (b.pair (p.pair v.snd.snd.snd)))
  have q := c.seq (pay_prepare _ h (fun i => by rw [cells_eq];exact le_rfl))
  exact (q.pair u.snd).thenFixed fixed_merge h

theorem publish (x : I → Job F) (G : I → Mem (Pile F)) {r : I → Mem Bool}
    (h : ∀ i, Safe (x i).1 (r i) (G i))
    (a : ∀ i, Old (x i).2 (x i).1.1.1 (x i).1.2.2.1) :
    Paced F x G (fun i => cost (x i)) (fun i => logFactor (cells (x i))) := by
  refine ((pay_layout x).paced _).seq ?_
  refine Paced.install (twinSeal F) (fun i => tableAt (x i)) ?_
    (fun i => by rw [population,cost,Nat.cast_add,Nat.cast_one])
    (fun i => (period _).le)
  have v := make_row (fun j : I × ℕ => (saved (x j.1),j.2))
    (fun j => borrow (tableAt (x j.1))) (fun j => fit_saved _ (h j.1))
    (fun j => rate_saved _ (a j.1))
  exact v.congr (fun j => congrFun (output _ (a j.1) (h j.1)) j.2)

end

/-! The sparse transcript and the frozen directory jointly reconstruct the projected stacks. The construction charge is linear in the width, transcript and previously retained directory. -/
section
open Finset Phys.Uncut
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
variable {i j k l n t σ : ℕ} {G G₀ Z : Mem (Pile F)}
variable {u m h : ℕ} {q : Times} {z : Mem (Data F)} {g g₀ g' : Pile F}
  {p : Path F} {a : Rows F}
variable {A : Mem (Event F)} {e : Event F}
variable {x : Cabinet F} {prev : Mem Bool}
variable {c : Cursor F} {d : Directory F} {s : Survey F} {C : Mem (Cursor F)} {b : Block F}

abbrev Record (F : Type) := Receipt F × Seed F

def newSpace (y : Receipt F) := 5*(y.1.1 + recordCost y.2.1 y.1.2)
def space (y : Record F) := newSpace y.1 + capacity y.2
def charge (y : Record F) := ((space y+1:ℕ):ℝ)
def job (y : Record F) : Job F := (issueReceipt y.1,y.2)

theorem space_bound (y : Record F) : cells (job y) ≤ space y :=
  Nat.add_le_add_right (receipt_bound y.1) _

theorem fee_le (y : Record F) : fee y.1 ≤ charge y := by
  apply Nat.cast_le.mpr
  dsimp only [space,newSpace]
  omega

theorem job_paid (x : I → Record F) :
    Paid F x (fun i => job (x i)) (fun i => charge (x i)) := by
  have u := Paid.input (F:=F) (a:=x) (T:=fun i => charge (x i))
  exact (u.fst.seq ((receipt_paid _).mono (fun i => fee_le (x i)))).pair u.snd

theorem reconstruct (x : I → Record F) (G : I → Mem (Pile F))
    (h : ∀ i, Safe (issueReceipt (x i).1) (fun _ => true) (G i))
    (a : ∀ i, Old (x i).2 (x i).1.1.1 (x i).1.2.2.1) :
    Paced F x G (fun i => charge (x i)) (fun i => logFactor (space (x i))) := by
  refine ((job_paid x).paced _).seq ?_
  have u := publish (fun i => job (x i)) G (r:=fun _ _ => true) h a
  exact (u.mono (fun i => Nat.cast_le.mpr (Nat.succ_le_succ (space_bound (x i))))).cap
    (fun i => logFactor_mono (space_bound (x i)))

def request (A : Mem (Event F)) (x : Cabinet F) (n m : ℕ) (info : Mem (ℕ × ℕ)) :
    Receipt F := ((n,m),A,(thin x).2,info)

end

end NR53.Front.Archive.Wide
