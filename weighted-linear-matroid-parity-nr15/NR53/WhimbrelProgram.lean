import NR53.PoolLeaves
import NR53.WhimbrelBoth
import NR53.PoolLift
import NR53.PoolTags

/-! The child receives a share charged against the output of this particular live call. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Substitute.Pool.Requests
open Matrix Finset Skew Wedge Wedge.Recover Branch
variable {F Y X : Type} [Field F] [DecidableEq F] {J : Type*}
variable {U V : Type} {q : Requests F X Y J}
variable {b₁ b₂ : Batch.Extra J (Bundle F Y)}

section
variable (a : Port F (InSlot F X) U) (b : Port F (Action F Y) V)
    (ht : J → ℕ) {o : V} {P : Request U V → Prop}

def Driven (q : Requests F X Y J) (P : Request U V → Prop)
    (ht : J → ℕ) (b₁ : Batch.Extra J (Bundle F Y)) :=
  ∃ w : {c // q.live c} → Request U V,
    (∀ c, P (w c) ∧ (w c).height < ht c.val.i ∧
      (w c).time ≤ q.price c.val.i c.val.j + b₁.leaf c.val) ∧
    Paid F (fun c : {c // q.live c} => q.askChild c) (fun c => (w c).arg) (fun c => q.fees c) ∧
    Paid F (fun c : {c // q.live c} => (q.askChild c,(w c).val)) (fun c => q.received c) (fun c => q.fees c)

theorem driven_leaves (blank : Fixed F (fun _ : Pool F × X => q.emptyId))
    (w : ∀ i, (q.pool i).n ≤ (q.pool i).t) (p : ∀ i, 0 < (q.pool i).n)
    (h : q.Driven P ht b₁) :
    System F o P (fun c : q.batch.larger.Call => (b₁.cut q.batch.length).slot a b ht c) := by
  let _ : DecidablePred q.live := fun _ => decEq _ _
  apply b₁.query_system b ht a (fun i => (p i).trans_le (w i)) (q.fixed blank)
  have u := (a.read.fst.snd.pair a.read.snd).seq (fixed_needs (F:=F) (X:=X))
  refine System.test (p:=q.live) u ?_ ?_ ?_
  · intro c
    rw [Batch.Extra.slot,Batch.query,a.back]
    by_cases g : q.live c
    · exact g.trans (decide_eq_true g).symm
    · exact (Bool.eq_false_iff.mpr g).trans (decide_eq_false g).symm
  · obtain ⟨s,h,k,l⟩ := h
    let f := fun i : {c // q.live c} => i.val
    have d := (frame_ok w).pull f
    have m := (ask_paid w).pull f
    refine System.one d s (fun i => ⟨(h i).1,(h i).2.1⟩)
      (fun i => by
        simp only [Batch.Extra.slot,Batch.Extra.real]
        exact (add_le_add_right (h i).2.2 _).trans (by
          rw [← add_assoc]
          exact add_le_add_left (full_cost i.val) _)) ?_ ?_
    · exact (a.input _ d).seq (m.seq k)
    · have v := Paid.input (F:=F) (a:=fun i => (q.wired (f i),(s i).val))
        (T:=fun i => q.fees (f i))
      have r := (v.fst.pair (((v.fst.seq m).pair v.snd).seq l)).seq (resume w)
      exact (a.product Port.identity).paid b d r
  · have d := (frame_ok w).pull (fun i : {c // ¬q.live c} => i.val)
    exact System.zero d (fun i => (le_add_of_nonneg_right (q.nn i.val.i i.val.j)).trans
      ((full_cost i.val).trans (le_add_of_nonneg_right ((b₁.cut q.batch.length).nn ..)))) (a.paid b d (skip w blank))

end

/-! Both padded kernels and their leaves carry the same resulting bundle when the enclosing program changes. -/
section
variable {W Z : Type} {P : Request U V → Prop} {D : Request W Z → Prop}
    {ht : J → ℕ}

theorem Driven.lift (h : q.Driven P ht b₁) (a : Port F U W) (b : Port F V Z)
    (w : ∀ i, (q.pool i).n ≤ (q.pool i).t) (g : ∀ c, P c → D (a.move b c)) :
    q.Driven D ht b₁ := by
  obtain ⟨s,k,l,m⟩ := h
  have t := (frame_ok w).pull (fun i : {c // q.live c} => i.val)
  refine ⟨fun c => a.move b (s c),fun c => ⟨g _ (k _).1,(k _).2⟩,
    l.thenFixed a.send t,?_⟩
  have p := Paid.input (F:=F) (a:=fun i : {c // q.live c} => (q.askChild i,b.put (s i).val))
    (T:=fun i => q.fees i)
  exact (p.fst.pair (p.snd.seq (b.input _ t))).seq m

def responding (q : Requests F X Y J) (p : Plug F X Y U V) (ht : J → ℕ)
    (s : ℝ) (b₁ : Batch.Extra J (Bundle F Y)) : q.Side → Request U V :=
  Sum.elim ((b₁.cut q.batch.length).matrix p.arg.l p.ans.l ht s) ((b₁.cut q.batch.length).slot p.arg.r p.ans.r ht)

theorem respond_system (p : Plug F X Y U V) {s : ℝ} {o : V} {P : Request U V → Prop}
    (prod : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 < s)
    (blank : Fixed F (fun _ : Pool F × X => q.emptyId))
    (w : ∀ i, (q.pool i).n ≤ (q.pool i).t) (pos : ∀ i, 0 < (q.pool i).n)
    (ht : J → ℕ) (h : q.Driven P ht b₁) (g : ∀ j, P (q.responding p ht s b₁ j)) :
    System F o P (q.responding p ht s b₁) := by
  have u : System F o P (fun j : q.batch.larger.Job =>
      (b₁.cut q.batch.length).matrix p.arg.l p.ans.l ht s j) :=
    (b₁.cut q.batch.length).matrix_system p.arg.l p.ans.l p.arg.r p.ans.r ht prod hs
      (Fixed.right.seq (q.fixed blank)) (fun j => g (.inl j)) (fun c => g (.inr c))
  exact u.split (driven_leaves p.arg.r p.ans.r ht blank w pos h) p.arg.test
    (fun _ => p.arg.left _) (fun _ => p.arg.right _)

end

/-! Charge the correlated pair of responses after the row update changed the column query. -/
section
variable {T : J → ℝ}
variable {A : Type} {L : Requests F X Y J} {R : Requests F A Y J}
    {E : J → Grid F} {s : ℝ} {N j ht : J → ℕ} {τ : J → Tags}
    {r : J → Request U V}
variable {W Z : Type} {K : Type*} {e : K → Request U V} {f : U → Bool}

section

def reserve (L : Requests F X Y J) (R : Requests F A Y J) (E : J → Grid F)
    (b₁ b₂ : Batch.Extra J (Bundle F Y)) (i : J) :=
  b₁.total L.batch (L.batch.rows R.batch E) i +
    b₂.total R.batch (R.batch.output (L.batch.colTest R.batch E)) i

theorem reserve_nn (i : J) : 0 ≤ L.reserve R E b₁ b₂ i :=
  add_nonneg (sum_nonneg fun _ _ => b₁.nn ..) (sum_nonneg fun _ _ => b₂.nn ..)

namespace Stage
variable (c : L.Stage R E N j τ s r ht T)
    (prod : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 < s)
include c prod hs

theorem responsive (a : Port F U W) (b : Port F V Z)
    (l : Plug F X Y W Z) (m : Plug F A Y W Z)
    {P : Request W Z → Prop} {o : Z}
    (cap : ∀ i, Batch.load s * T i + (L.batch.sumFee i + R.batch.sumFee i) +
      L.reserve R E b₁ b₂ i ≤ (r i).time)
    (left : ∀ i, P (L.responding l ht s b₁ i)) (right : ∀ i, P (R.responding m ht s b₂ i)) :
    System F o P (fun i => a.move b (r i)) := by
  have k := c.budget prod hs
  refine (c.setup.criteria prod hs).responsive ht l.arg.l m.arg.l l.ans.l m.ans.l b₁ b₂ c.rank
    (fun i => left (.inl i)) (fun i => right (.inl i)) c.low cap ?_ ?_
  · exact (a.input _ k).seq c.feed.fst
  · exact (a.product Port.identity).paid b k (c.finish prod hs)

end Stage

end

/-! A change of time in the proof does not change the program input or the dispatch bits. -/
theorem responding_arg (p : Plug F X Y U V) (ht : J → ℕ) (s : ℝ)
    (b₁ : Batch.Extra J (Bundle F Y)) (i : q.Side) :
    (q.responding p ht s b₁ i).arg = (q.side p ht s i).arg := by
  cases i <;> rfl

def measuredLevels (L : Requests F X Y J) (R : Requests F A Y J) (s : ℝ) (ht : J → ℕ)
    (l : Plug F X Y W Z) (m : Plug F A Y W Z) (b₁ b₂ : Batch.Extra J (Bundle F Y)) :=
  Sum.elim (L.responding l ht s b₁) (R.responding m ht s b₂)

def measuredAll (p : Link (J:=J) F X A Y U V W Z) (r : J → Request U V) (e : K → Request U V)
    (L : Requests F X Y J) (R : Requests F A Y J) (s : ℝ) (ht : J → ℕ)
    (b₁ b₂ : Batch.Extra J (Bundle F Y)) :=
  Sum.elim (fun i => p.arg.move p.ans (Sum.elim r e i)) (measuredLevels L R s ht p.left p.right b₁ b₂)

/-! Close the enlarged request family. All recursive edges refer to genuine requests at a strictly lower height. -/
section

structure MeasuredTree (L : Requests F X Y J) (R : Requests F A Y J) (E : J → Grid F)
    (N j : J → ℕ) (τ : J → Tags) (s : ℝ) (r : J → Request U V) (ht : J → ℕ)
    (T : J → ℝ) (e : K → Request U V) (f : U → Bool)
    (b₁ b₂ : Batch.Extra J (Bundle F Y)) : Prop where
  stage : L.Stage R E N j τ s r ht T
  limit : ∀ i, Batch.load s * T i + (L.batch.sumFee i + R.batch.sumFee i) +
    L.reserve R E b₁ b₂ i ≤ (r i).time
  branch : Fixed F f
  internal : ∀ i, f (r i).arg = true
  external : ∀ k, f (e k).arg = false
  time : Budget fun k => (e k).time
  tip : Paid F (fun k => (e k).arg) (fun k => (e k).val) (fun k => (e k).time)
  emptyL : Fixed F (fun _ : Pool F × X => L.emptyId)
  emptyR : Fixed F (fun _ : Pool F × A => R.emptyId)
  viaL : L.Driven (Set.range (Sum.elim r e)) ht b₁
  viaR : R.Driven (Set.range (Sum.elim r e)) ht b₂

namespace MeasuredTree
variable (t : L.MeasuredTree R E N j τ s r ht T e f b₁ b₂)
    (prod : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 < s)
    (p : Link (J:=J) F X A Y U V W Z) {o : Z}
include t prod hs

theorem matrix : System F o (Set.range (measuredAll p r e L R s ht b₁ b₂))
    (measuredLevels L R s ht p.left p.right b₁ b₂) := by
  have a : ∀ c, c ∈ Set.range (Sum.elim r e) →
      p.arg.move p.ans c ∈ Set.range (measuredAll p r e L R s ht b₁ b₂) :=
    fun _ ⟨i,b⟩ => ⟨.inl i,congrArg (p.arg.move p.ans) b⟩
  have g := t.stage.setup
  have l : System F o (Set.range (measuredAll p r e L R s ht b₁ b₂)) (L.responding p.left ht s b₁) :=
    respond_system p.left prod hs t.emptyL (fun i => (g i).lt) (fun i => (g i).pos)
      ht (t.viaL.lift p.arg p.ans (fun i => (g i).lt) a) (fun i => ⟨.inr (.inl i),rfl⟩)
  have m : System F o (Set.range (measuredAll p r e L R s ht b₁ b₂)) (R.responding p.right ht s b₂) :=
    respond_system p.right prod hs t.emptyR (fun i => (g i).rt)
      (fun i => (g i).pos.trans_eq (g i).dim.symm)
      ht (t.viaR.lift p.arg p.ans (fun i => (g i).rt) a) (fun i => ⟨.inr (.inr i),rfl⟩)
  exact l.split m p.pick
    (fun i => by rw [responding_arg]; exact (p.onLeft L s ht i).2)
    (fun i => by rw [responding_arg]; exact (p.onRight R s ht i).2)

theorem combined : System F o (Set.range (measuredAll p r e L R s ht b₁ b₂)) (measuredAll p r e L R s ht b₁ b₂) := by
  let D := Set.range (measuredAll p r e L R s ht b₁ b₂)
  have a : System F o D (fun i => p.arg.move p.ans (r i)) :=
    t.stage.responsive prod hs p.arg p.ans p.left p.right t.limit
      (fun i => ⟨.inr (.inl i),rfl⟩) (fun i => ⟨.inr (.inr i),rfl⟩)
  have b : System F o D (fun k => p.arg.move p.ans (e k)) :=
    terminals e t.time t.tip p.arg p.ans
  have u : System F o D (fun i => p.arg.move p.ans (Sum.elim r e i)) := by
    have m := a.split b (p.arg.read.seq t.branch)
      (fun i => by rw [Port.move,p.arg.back,t.internal])
      (fun k => by rw [Port.move,p.arg.back,t.external])
    convert m using 1
    funext i
    cases i <;> rfl
  refine u.split (t.matrix prod hs p) p.test (fun i => p.main _) ?_
  rintro (i|i)
  · change p.outer (L.responding p.left ht s b₁ i).arg = false
    rw [responding_arg]
    exact (p.onLeft L s ht i).1
  · change p.outer (R.responding p.right ht s b₂ i).arg = false
    rw [responding_arg]
    exact (p.onRight R s ht i).1

end MeasuredTree

end

/-! A single program realizes the replies and their joint bound, independently of the analytic cost assigned to each possible reply. -/
namespace MeasuredTree
variable (t : L.MeasuredTree R E N j τ s r ht T e f b₁ b₂)
    (prod : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 < s)

include t prod hs

theorem budget : Budget fun i => (Sum.elim r e i).time := by
  rintro (i|k)
  · have h : 1 ≤ Batch.load s := le_add_of_nonneg_right
      (mul_nonneg (zero_le_two.trans (Batch.factor_low hs)) (by positivity))
    have a := one_le_mul_of_one_le_of_one_le h (t.stage.budget prod hs i)
    have b (q : Requests F X Y J) : 0 ≤ q.batch.sumFee i := sum_nonneg fun _ _ => q.nn _ _
    have c : 0 ≤ R.batch.sumFee i := sum_nonneg fun _ _ => R.nn _ _
    exact (a.trans (le_add_of_nonneg_right (add_nonneg (b L) c))).trans (t.stage.cap i)
  · exact t.time k

theorem paid (x : Blank F X) (a : Blank F A) (y : Blank F Y)
    (u : Blank F U) (v : Blank F V) {H : Type*} (entry : H → J ⊕ K)
    (fuel : H → ℕ) (h : ∀ i, (Sum.elim r e (entry i)).height < fuel i) :
    Paid F (fun i => ((Sum.elim r e (entry i)).arg,fuel i))
      (fun i => (Sum.elim r e (entry i)).val) (fun i => (Sum.elim r e (entry i)).time) := by
  let p := tags (J:=J) x a y u v
  let o := v.box ((sideY y).box (sideY y))
  have g := t.combined (o:=o.val) prod hs p
  exact g.atPort o.fixed p.arg p.ans (fun i => Sum.elim r e (entry i))
    (fun i => .inl (entry i)) (fun _ => rfl) fuel h ((t.budget prod hs).pull entry)

end MeasuredTree

end

end NR53.Substitute.Pool.Requests
