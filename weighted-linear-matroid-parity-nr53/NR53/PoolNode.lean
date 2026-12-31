import NR53.PoolRebuild
import NR53.PoolSolve

/-! Both passes are complete when this table is assembled. Re-evaluation of child programs is unnecessary. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Substitute
open Matrix Finset Skew Wedge Wedge.Recover
variable {F Y : Type} [Field F]
namespace Pool
variable {x : Pool F} {j N : ℕ} {z v : Mem F} {d : F}

section
variable {r : Pool F} {E : Grid F} {o : Results F Y}
  {n : ℕ}
variable [DecidableEq F] {J : Type*} {T : J → ℝ} {s : ℝ}
  {X : Type} {a : J → X}

section

structure Fits (x r : Pool F) (t : ℝ) : Prop where
  pos : 0 < x.n
  left : x.n ≤ x.t
  right : x.n ≤ r.t
  room : (x.t:ℝ)*r.t ≤ t

variable {l p : J → Pool F} {C : J → Grid F} {u : J → Results F Y}

omit [DecidableEq F] [Field F] in
theorem Fits.bounds {d' : ℝ} (h : Fits x r d') :
    (x.t:ℝ) ≤ d' ∧ (r.t:ℝ) ≤ d' ∧ (x.t:ℝ)*r.t ≤ d' :=
  ⟨(le_mul_of_one_le_right (Nat.cast_nonneg _) (Nat.one_le_cast.mpr
    (h.pos.trans_le h.right))).trans h.room,
    (le_mul_of_one_le_left (Nat.cast_nonneg _) (Nat.one_le_cast.mpr
    (h.pos.trans_le h.left))).trans h.room,h.room⟩

theorem paid_final (b : Budget T) (m : ∀ i, Fits (l i) (p i) (T i))
    (L : Paid F a l T) (R : Paid F a p T) (G : Paid F a C T) (U : Paid F a u T) :
    Paid F a (fun i => (l i).finalTable (p i) (C i) (u i)) T := by
  have e := fun i => (m i).bounds
  have v := paid_collapse b e (fun i => (m i).pos.trans_le (m i).right)
    (fun i => (m i).right) L.fst.snd R.fst.snd L.fst.fst R.snd.fst G U.snd
  have c (i) : ((l i).n:ℝ)*(l i).t ≤ T i := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (m i).right)
      (Nat.cast_nonneg _)).trans (m i).room
  have k := paid_accumulate b (Budget.of_nat (fun i => (m i).pos.trans_le (m i).left))
    c L.fst.fst L.fst.snd ((Fixed.num 0).paid _ b) L.snd.fst v U.fst
  have g := Fixed.var (F:=F) (X:=ℕ × Grid F)
  have f := Fixed.var (F:=F) (X:=((ℕ × Grid F) × ℕ) × ℕ)
  have q (i) := (Nat.cast_le.mpr (m i).left).trans (e i).1
  exact (L.fst.fst.pair k).seq (g.fst.payRect g.fst
    ((f.fst.fst.snd.get f.fst.snd).get ((Fixed.num 0).inc f.snd)) _ b
    (fun i => ⟨q i,q i,(mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (m i).left)
      (Nat.cast_nonneg _)).trans (c i)⟩))

end

/-! Scalar charges for skew completion and for reading out all physical columns with the recorded ownership bits. -/
section
variable {u : J → Results F Y} {n N : J → ℕ} {m : J → Tags} {B : J → Grid F}

theorem paid_biGrid (b : Budget T) (d : Paid F a n T) (e : Paid F a B T)
    (w : ∀ i, ((n i+n i:ℕ):ℝ) ≤ T i ∧ ((n i+n i:ℕ):ℝ)^2 ≤ T i) :
    Paid F a (fun i => biGrid (n i) (B i)) T := by
  have f := Fixed.var (F:=F) (X:=ℕ × Grid F)
  have z := Fixed.var (F:=F) (X:=((ℕ × Grid F) × ℕ) × ℕ)
  have v := z.fst.fst
  have i := z.fst.snd
  have j := z.snd
  have k := f.fst.inc f.fst
  have p := (v.snd.get (j.dec v.fst)).get i
  have q := (v.snd.get (i.dec v.fst)).get j
  have h := Fixed.by_test (i.lt v.fst) (Fixed.by_test (j.lt v.fst) (.lit 0) p)
    (Fixed.by_test (j.lt v.fst) ((Fixed.lit 0).sub q) (.lit 0))
  apply ((d.pair e).seq (k.payRect k h _ b (fun i =>
    ⟨(w i).1,(w i).1,by simpa only [pow_two] using (w i).2⟩))).congr
  intro i
  simp [biGrid]

theorem paid_physical (b : Budget T) (r : Paid F a N T) (d : Paid F a n T)
    (c : Paid F a m T) (l : Paid F a u T)
    (w : ∀ i, (N i:ℝ) ≤ T i ∧ ((n i+n i:ℕ):ℝ) ≤ T i ∧
      (N i:ℝ)*((n i+n i:ℕ):ℝ) ≤ T i) :
    Paid F a (fun i => rectangle (N i) (n i+n i) (projectAt (m i) (n i) (u i))) T := by
  let P := ℕ × ℕ × Tags × Results F Y
  have v := Fixed.var (F:=F) (X:=P)
  have z := Fixed.var (F:=F) (X:=(P × ℕ) × ℕ)
  have h := z.fst.fst.snd
  have i := z.fst.snd
  have j := z.snd
  have s := h.snd.fst.snd.get j
  have g := h.snd.snd
  have y := Fixed.by_test (j.lt h.fst) (g.fst.get j) (g.snd.get (j.dec h.fst))
  have k := Fixed.by_test (s.eq (.num 0)) (.lit 0)
    (Fixed.by_test (s.eq (.num 1)) (y.snd.snd.fst.get i)
     (Fixed.by_test (s.eq ((Fixed.num 2).inc i)) (.lit 1) (.lit 0)))
  exact (r.pair (d.pair (c.pair l))).seq
    (v.fst.payRect (v.snd.fst.inc v.snd.fst) k _ b w)

end

end

/-! The physical cofactor packet is built from the two actual sets of outputs and the original candidate table. Its tags identify precisely the two prescribed gates. -/
section

def packet (x r : Pool F) (E : Grid F) (o : Results F Y) (N : ℕ)
    (t : Tags) : Cofactor.Packet F :=
  ((x.n+x.n,N),t.1,biGrid x.n (x.finalTable r E o),
    rectangle N (x.n+x.n) (projectAt t x.n o))

def report [DecidableEq F] (x r : Pool F) (E : Grid F) (o : Results F Y)
    (N j : ℕ) (t : Tags) : F × Mem F :=
  let v := Cofactor.decode (x.packet r E o N t)
  (v.1,store v.2 j 0)

theorem clear_out (v : Mem F) (k : Fin N) :
    atN N (store v k.val 0) = clear k (atN N v) := by
  funext i
  by_cases h : i = k
  · subst i; simp [atN]
  · rw [clear_other _ h]
    exact store_other _ _ (fun e => h (Fin.ext e))

variable {V H : Type} [DecidableEq V]
namespace Channels
variable {c : Channels F Y V N} {u : V → Bundle F Y}
variable [DecidableEq F] [Fintype V] {r : Pool F} {E : Grid F}
  {y t : Y} {g f : Child F Y} {o : Results F Y} {Q : H → FamilyOut F (Fin N)}
  {a : V → H} {A : Form F (Fin N → F)}
variable {I : Type} [Fintype I] {D : Family F (Fin N) I}
  {R : Hubs D H} {G : R.Resolution} {k : H}
  {U W : Mem (Space F (Fin N) V)} {e : Fin x.n ⊕ Fin x.n ≃ Gates V}
  {pin : Fin N} {z b : Fin N → F} {τ : Tags}

variable (q : c.internal.Given x r U W e y t g f) (s : Solved x r E y t g f o)
  (m : Display x r U W (Recover.combined (matrixForm D.form) (G.row k) z) E)
  (l : Labeled c e τ)
include q s m l

theorem packet_ok :
    let B := c.internal.returned e o
    let M := c.vec B
    let A := matrixForm D.form
    Cofactor.Encoded (x.packet r E o N τ)
      (border (Cofactor.inside A (scalar B) M (G.row k)) (Skew.cons 0 (Cofactor.project M z)))
      M (slot e) (Equiv.refl _) := by
  dsimp only
  refine ⟨?_,l.test,l.source,?_⟩
  · rw [← Recover.expressed]
    exact m.matrix (q.shows s)
  · intro i j
    change rectangle N (x.n+x.n) (projectAt τ x.n o) i.val (slot e j).val = _
    rw [rectangle_in _ i.isLt (slot e j).isLt]
    exact l.read o i j

theorem real
    (h : Function.Injective a) (p : ∀ i, G.together k (a i)) (d : z pin = 0)
    (u : ∀ i, Q (a i) = c.member i (c.internal.returned e o i).2.2) :
    let v := x.report r E o N pin.val τ
    Shot (parent G k pin b A Q) pin z v.1 (atN N v.2) := by
  have w := branch_shot (A:=A) (b:=b) q s m h p d u
  have v := (packet_ok q s m l).result (branch_test q s m)
  dsimp only [Cofactor.up] at w
  rw [← v] at w
  dsimp only [report]
  rw [clear_out]
  exact w

end Channels

end

/-! The final square test and physical projection fit in the candidate rectangle plus one inverse and a linear pass per physical axis. -/
section
variable {r : Pool F} {E : Grid F} {o : Results F Y}
  {n : ℕ}
variable [DecidableEq F] {J : Type*} {T : J → ℝ} {s : ℝ}
  {X : Type} {a : J → X}

def work (s : ℝ) (x r : Pool F) (N : ℕ) :=
  (x.t:ℝ)*r.t + (((x.n+x.n:ℕ):ℝ)^s + N*((x.n+x.n:ℕ):ℝ))

structure Invoice (s : ℝ) (x r : Pool F) (N : ℕ) (t : ℝ) : Prop where
  gt : 2 < s
  pos : 0 < x.n
  left : x.n ≤ x.t
  right : x.n ≤ r.t
  pays : work s x r N ≤ t

namespace Invoice
omit [DecidableEq F]
variable {u : ℝ} (q : Invoice s x r N u)
include q
omit [Field F] in
theorem fits : Fits x r u :=
  ⟨q.pos,q.left,q.right,(le_add_of_nonneg_right (by positivity)).trans q.pays⟩

omit [Field F] in
theorem cost : ((x.n+x.n:ℕ):ℝ)^s + N*((x.n+x.n:ℕ):ℝ) ≤ u :=
  (le_add_of_nonneg_left (by positivity)).trans q.pays

omit [Field F] in
theorem square :
    ((x.n+x.n:ℕ):ℝ) ≤ u ∧ ((x.n+x.n:ℕ):ℝ)^2 ≤ u := by
  have h : (1:ℝ) ≤ ((x.n+x.n:ℕ):ℝ) := Nat.one_le_cast.mpr (Nat.add_pos_left q.pos _)
  have f : ((x.n+x.n:ℕ):ℝ)^s ≤ u := (le_add_of_nonneg_right (by positivity)).trans q.cost
  have w : ((x.n+x.n:ℕ):ℝ)^2 ≤ u := by
    rw [← Real.rpow_natCast]
    exact (Real.rpow_le_rpow_of_exponent_le h (by norm_num; exact q.gt.le)).trans f
  exact ⟨(by nlinarith),w⟩

omit [Field F] in
theorem pair :
    (N:ℝ) ≤ u ∧ ((x.n+x.n:ℕ):ℝ) ≤ u ∧ (N:ℝ)*((x.n+x.n:ℕ):ℝ) ≤ u := by
  have h : (1:ℝ) ≤ ((x.n+x.n:ℕ):ℝ) := Nat.one_le_cast.mpr (Nat.add_pos_left q.pos _)
  have v : (N:ℝ)*((x.n+x.n:ℕ):ℝ) ≤ u :=
    (le_add_of_nonneg_left (by positivity)).trans q.cost
  exact ⟨(le_mul_of_one_le_right (by positivity) h).trans v,q.square.1,v⟩

omit [Field F] in
theorem one : 1 ≤ u := le_trans (Nat.one_le_cast.mpr (Nat.add_pos_left q.pos _)) q.square.1

end Invoice

variable {l p : J → Pool F} {C : J → Grid F} {u : J → Results F Y}
  {dims pin : J → ℕ} {tag : J → Tags}
theorem paid_report (P : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 < s)
    (m : ∀ i, Invoice s (l i) (p i) (dims i) (T i))
    (L : Paid F a l T) (R : Paid F a p T) (G : Paid F a C T) (U : Paid F a u T)
    (D : Paid F a dims T) (K : Paid F a pin T) (B : Paid F a tag T) :
    Paid F a (fun i => (l i).report (p i) (C i) (u i) (dims i) (pin i) (tag i)) T := by
  have b : Budget T := fun i => (m i).one
  have n : Paid F a (fun i => (l i).n) T := L.fst.fst
  have g := paid_final b (fun i => (m i).fits) L R G U
  have y := paid_biGrid b n g (fun i => (m i).square)
  have j := paid_physical b D n B U (fun i => (m i).pair)
  let e := fun i => (l i).packet (p i) (C i) (u i) (dims i) (tag i)
  have q : Paid F a e T :=
    (((n.pair n).thenFixed (Fixed.left.inc Fixed.right) b).pair D).pair
      (B.fst.pair (y.pair j))
  have v := q.seq ((Cofactor.paid_decode P hs e
    (fun i => Nat.add_pos_left (m i).pos _)).mono (U:=T) (fun i => (m i).cost))
  have r := Fixed.var (F:=F) (X:=(F × Mem F) × ℕ)
  exact (v.pair K).thenFixed (r.fst.fst.pair (r.fst.snd.put r.snd (.lit 0))) b

end

/-! One branch execution including both substitutions, return of their original payloads, and normalization by the actual cofactor. -/
section
variable [DecidableEq F] {J : Type*} {T : J → ℝ}
namespace Requests
variable {X A : Type} {L : Requests F X Y J} {R : Requests F A Y J}
  {E : J → Grid F}
variable {s : ℝ} {N j : J → ℕ} {τ : J → Tags}

section

abbrev Arg (F X A : Type) := Batch.Joint F (Pool F × X) (Pool F × A) × ℕ × ℕ × Tags
abbrev Answer (F Y : Type) := Results F Y × F × Mem F

def input (L : Requests F X Y J) (R : Requests F A Y J) (E : J → Grid F)
    (N j : J → ℕ) (τ : J → Tags) (i : J) : Arg F X A :=
  (L.batch.joint R.batch E i,N i,j i,τ i)

def answer (L : Requests F X Y J) (R : Requests F A Y J) (E : J → Grid F)
    (N j : J → ℕ) (τ : J → Tags) (i : J) : Answer F Y :=
  let a := L.batch.both R.batch E i
  (a,(L.pool i).report (R.pool i) (E i) a (N i) (j i) (τ i))

variable (a : L.Setup R E) (h : ProductSpec F s (fun n b => b ≤ n)) (k : 2 < s)
include a h k

end

/-! End-to-end recovery within one prepared branch. The postcondition quantifies over the physical interpretation of this actual instance and the payloads really returned. -/
section

def Returned (x r : Pool F) (E : Grid F) (N j : ℕ) (τ : Tags)
    (y t : Y) (g f : Child F Y) (o : Answer F Y) :=
  Solved x r E y t g f o.1 ∧
  ∀ (V H I : Type) [Fintype V] [DecidableEq V] [Fintype I]
    (c : Channels F Y V N) (D : Family F (Fin N) I) (R : Hubs D H)
    (G : R.Resolution) (k : H) (U W : Mem (Space F (Fin N) V))
    (e : Fin x.n ⊕ Fin x.n ≃ Gates V)
    (pin : Fin N) (z b : Fin N → F) (A : Form F (Fin N → F))
    (Q : H → FamilyOut F (Fin N)) (a : V → H),
    pin.val = j → c.internal.Given x r U W e y t g f →
    Display x r U W (Recover.combined (matrixForm D.form) (G.row k) z) E →
    Labeled c e τ → Function.Injective a → (∀ i, G.together k (a i)) → z pin = 0 →
    (∀ i, Q (a i) = c.member i (c.internal.returned e o.1 i).2.2) →
    Shot (parent G k pin b A Q) pin z o.2.1 (atN N o.2.2)

variable (a : L.Setup R E) (h : ProductSpec F s (fun n b => b ≤ n)) (k : 2 < s)
include a h k

end

end Requests
end

end Pool

end NR53.Substitute
