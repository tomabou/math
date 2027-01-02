import NR53.PoolLeaves
import NR53.BranchPorts
import NR53.PoolNode
import NR53.ChoiceAdaptive

/-! One orientation of the substitution algorithm. Both the matrix procedure and the callback routine are included in the same request family. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Substitute
open Matrix Finset Skew Wedge Wedge.Recover
variable {F Y : Type} [Field F]
namespace Pool
variable {x : Pool F} {j N : ℕ} {z v : Mem F} {d : F}
variable [DecidableEq F] {J : Type*} {T : J → ℝ}
variable {X : Type}
open Branch
namespace Requests
variable {U V : Type} {q : Requests F X Y J}

abbrev InMatrix (F X : Type) := Data F (ℕ × Pool F × X)
abbrev OutMatrix (F Y : Type) := Picks F (Bundle F Y)
abbrev InSide (F X : Type) := Blank.Box (InMatrix F X) (InSlot F X)
abbrev OutSide (F Y : Type) := Blank.Box (OutMatrix F Y) (Action F Y)

def poolBlank : Blank F (Pool F) :=
  (.pair (.pair .nat .nat) (.pair (.mem .nat) (.pair (.mem .nat)
    (.pair (.mem .bit) (.pair (.mem .bit) (.mem .nil))))))

def common (x : Blank F X) := Blank.nat.pair (poolBlank.pair x)
def matrixBlank (x : Blank F X) : Blank F (InMatrix F X) :=
  .pair .nat (.pair .nat (.pair .nat (.pair (.mem .nat) (.pair (common x) (.mem (.mem .nil))))))
def slotBlank (x : Blank F X) : Blank F (InSlot F X) :=
  (common x).pair (.pair .nat (.mem .nil))
def actionBlank (y : Blank F Y) : Blank F (Action F Y) :=
  .pair (.mem .nil) (.pair .nil (.pair (.mem .nil) y))
def sideX (x : Blank F X) : Blank F (InSide F X) :=
  (matrixBlank x).box (slotBlank x)
def sideY (y : Blank F Y) : Blank F (OutSide F Y) :=
  (actionBlank y).mem.box (actionBlank y)

structure Plug (F X Y U V : Type) [Field F] [DecidableEq F] where
  arg : Two F (InMatrix F X) (InSlot F X) U
  ans : Two F (OutMatrix F Y) (Action F Y) V

def plug (x : Blank F X) (y : Blank F Y) (a : Port F (InSide F X) U)
    (b : Port F (OutSide F Y) V) : Plug F X Y U V :=
  ⟨(Two.join (matrixBlank x) (slotBlank x)).through a,
    (Two.join (actionBlank y).mem (actionBlank y)).through b⟩

abbrev Side (q : Requests F X Y J) := q.batch.larger.Job ⊕ q.batch.larger.Call

def side (q : Requests F X Y J) (p : Plug F X Y U V) (ht : J → ℕ)
    (s : ℝ) : q.Side → Request U V :=
  Sum.elim (Batch.ticket p.arg.l p.ans.l ht s) (Batch.query p.arg.r p.ans.r ht)

theorem side_system (p : Plug F X Y U V) {s : ℝ} {o : V} {P : Request U V → Prop}
    (prod : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 < s)
    (blank : Fixed F (fun _ : Pool F × X => q.emptyId))
    (w : ∀ i, (q.pool i).n ≤ (q.pool i).t) (pos : ∀ i, 0 < (q.pool i).n)
    (ht : J → ℕ) (h : q.Children P ht) (g : ∀ j, P (q.side p ht s j)) :
    System F o P (q.side p ht s) := by
  have u : System F o P (fun j : q.batch.larger.Job =>
      Batch.ticket p.arg.l p.ans.l ht s j) :=
    Batch.matrix_system p.arg.l p.ans.l p.arg.r p.ans.r ht prod hs
      (Fixed.right.seq (q.fixed blank)) (fun j => g (.inl j)) (fun c => g (.inr c))
  exact u.split (leaves p.arg.r p.ans.r ht blank w pos h) p.arg.test
    (fun _ => p.arg.left _) (fun _ => p.arg.right _)

/-! Local data needed to link a physical branch to the two matrix routines. The allowance for all descendants is additive. -/
section
variable {A : Type} {L : Requests F X Y J} {R : Requests F A Y J}
    {E : J → Grid F} {s : ℝ} {N j ht : J → ℕ} {τ : J → Tags}
    {r : J → Request U V}

section

def own (L : Requests F X Y J) (R : Requests F A Y J) (N : J → ℕ)
    (s : ℝ) (i : J) :=
  L.batch.localCost R.batch s i + Pool.work s (L.pool i) (R.pool i) (N i)

structure Stage (L : Requests F X Y J) (R : Requests F A Y J) (E : J → Grid F)
    (N j : J → ℕ) (τ : J → Tags) (s : ℝ) (r : J → Request U V) (ht : J → ℕ)
    (T : J → ℝ) : Prop where
  setup : L.Setup R E
  feed : Paid F (fun i => (r i).arg) (L.input R E N j τ) T
  take : Paid F (fun i => ((r i).arg,L.answer R E N j τ i)) (fun i => (r i).val) T
  time : ∀ i, L.own R N s i ≤ T i
  rank : ∀ i, ht i + 1 + Nat.clog 2 (L.pool i).n < (r i).height
  cap : ∀ i, Batch.load s * T i + (L.batch.sumFee i + R.batch.sumFee i) ≤ (r i).time

variable {W Z : Type}
namespace Stage
variable (c : L.Stage R E N j τ s r ht T)
    (prod : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 < s)

theorem low (c : L.Stage R E N j τ s r ht T) (i : J) :
    L.batch.localCost R.batch s i ≤ T i :=
  (le_add_of_nonneg_right (by unfold Pool.work; positivity)).trans (c.time i)

include c prod hs

theorem budget : Budget T :=
  fun i => ((c.setup.criteria prod hs).bounds i).1.trans (c.low i)

theorem invoice (i : J) : Invoice s (L.pool i) (R.pool i) (N i) (T i) :=
  ⟨hs,(c.setup i).pos,(c.setup i).lt,(c.setup i).dim.symm.le.trans (c.setup i).rt,
    (le_add_of_nonneg_left (zero_le_one.trans
      ((c.setup.criteria prod hs).bounds i).1)).trans (c.time i)⟩

theorem finish :
    Paid F (fun i => ((r i).arg,L.batch.both R.batch E i)) (fun i => (r i).val) T := by
  let f := fun i => ((r i).arg,L.batch.both R.batch E i)
  have v := Paid.input (F:=F) (a:=f) (T:=T)
  have d := v.fst.seq c.feed
  have u := d.fst.snd.snd
  have m := d.snd
  have p := paid_report prod hs (c.invoice prod hs) u.fst.snd.snd.fst.fst
    u.snd.snd.snd.fst.fst d.fst.snd.fst v.snd m.fst m.snd.fst m.snd.snd
  exact (v.fst.pair (v.snd.pair p)).seq c.take

theorem system (a : Port F U W) (b : Port F V Z)
    (l : Plug F X Y W Z) (m : Plug F A Y W Z)
    {P : Request W Z → Prop} {o : Z}
    (left : ∀ i, P (L.side l ht s i)) (right : ∀ i, P (R.side m ht s i)) :
    System F o P (fun i => a.move b (r i)) := by
  have k := c.budget prod hs
  refine (c.setup.criteria prod hs).adaptive ht l.arg.l m.arg.l l.ans.l m.ans.l c.rank
    (fun i => left (.inl i)) (fun i => right (.inl i)) c.low c.cap ?_ ?_
  · exact (a.input _ k).seq c.feed.fst
  · exact (a.product Port.identity).paid b k (c.finish prod hs)

end Stage

end

/-! Relabel recursive calls into a larger program without changing the normalized test, returned coefficient or price. -/
section
variable {W Z : Type} {P : Request U V → Prop} {D : Request W Z → Prop}
    {ht : J → ℕ}

theorem Children.lift (h : q.Children P ht) (a : Port F U W) (b : Port F V Z)
    (w : ∀ i, (q.pool i).n ≤ (q.pool i).t) (g : ∀ c, P c → D (a.move b c)) :
    q.Children D ht := by
  obtain ⟨s,k,l,m⟩ := h
  have t := (frame_ok w).pull (fun i : {c // q.live c} => i.val)
  refine ⟨fun c => a.move b (s c),fun c => ⟨g _ (k _).1,(k _).2⟩,
    l.thenFixed a.send t,?_⟩
  have p := Paid.input (F:=F) (a:=fun i : {c // q.live c} => (q.askChild i,b.put (s i).val))
    (T:=fun i => q.fees i)
  exact (p.fst.pair (p.snd.seq (b.input _ t))).seq m

theorem terminals {K : Type*} (e : K → Request U V)
    (t : Budget fun k => (e k).time)
    (p : Paid F (fun k => (e k).arg) (fun k => (e k).val) (fun k => (e k).time))
    (a : Port F U W) (b : Port F V Z) {o : Z} :
    System F o D (fun k => a.move b (e k)) :=
  System.zero t (fun _ => le_rfl) (a.paid b t p)

def levels (L : Requests F X Y J) (R : Requests F A Y J) (s : ℝ) (ht : J → ℕ)
    (l : Plug F X Y W Z) (m : Plug F A Y W Z) :=
  Sum.elim (L.side l ht s) (R.side m ht s)

theorem exposed (q : Requests F X Y J) (s : ℝ) (ht : J → ℕ)
    (x : Blank F X) (y : Blank F Y) (a : Port F (InSide F X) W)
    (b : Port F (OutSide F Y) Z) (i : q.Side) :
    ∃ t, (q.side (plug x y a b) ht s i).arg = a.put t := by
  cases i <;> exact ⟨_,rfl⟩

end

end

end Requests
end Pool

end NR53.Substitute
