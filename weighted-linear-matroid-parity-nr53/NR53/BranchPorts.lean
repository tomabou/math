import NR53.Budget
import NR53.PaidSplit

/-! Bounded recursion with dependent subproblems. Only the argument of a request is submitted to the machine. The height and cost in each request are proof data. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Branch
open Finset
variable {X Y F : Type} [Field F] [DecidableEq F] {I : Type*}

section

structure Request (X Y : Type) where
  arg : X
  val : Y
  height : ℕ
  time : ℝ

structure Round (X Y : Type) where
  root : Request X Y
  n : ℕ
  sub : ℕ → Request X Y
  fee : ℝ

namespace Round

def replies (r : Round X Y) (z : Y) (k : ℕ) : Mem Y :=
  tab z k fun j => (r.sub j).val

def arg (r : Round X Y) := r.root.arg
def ask (r : Round X Y) (z : Y) (k : ℕ) := ((r.arg,k),r.replies z k)
def endArg (r : Round X Y) (z : Y) := (r.arg,r.replies z r.n)

def Billed (r : Round X Y) :=
  r.fee + ∑ j ∈ range r.n, (r.sub j).time ≤ r.root.time

def Linked (r : Round X Y) (P : Request X Y → Prop) :=
  ∀ j, j < r.n → P (r.sub j) ∧ (r.sub j).height < r.root.height

end Round

structure Built (F : Type) [Field F] [DecidableEq F] (z : Y)
    (r : I → Round X Y) : Prop where
  budget : Budget fun i => (r i).fee
  size : ∀ i, (r i).n ≤ 2
  init : Paid F (fun i => (r i).arg) (fun i => (r i).n) (fun i => (r i).fee)
  ask : Paid F (fun k : Tick (fun i => (r i).n) => (r k.1).ask z k.2.val)
    (fun k => ((r k.1).sub k.2.val).arg) (fun k => (r k.1).fee)
  finish : Paid F (fun i => (r i).endArg z) (fun i => (r i).root.val)
    (fun i => (r i).fee)

def code (b : Code F X Y) (p : Code F X ℕ) (c : Code F ((X × ℕ) × Mem Y) X)
    (e : Code F (X × Mem Y) Y) : Code F (X × ℕ) Y :=
  .divide b (.seq .fst (.pair p (.seq b .empty)))
    (.seq (.pair (.pair (.seq .fst (.seq .fst .fst)) (.seq .fst .snd)) .snd) c)
    (.seq (.pair (.pair (.seq .fst .snd) (.seq .fst (.seq .fst .snd))) .snd) .put)
    (.seq (.pair (.seq .fst .fst) .snd) e)

def step (run : X → Y × ℕ) (c : Code F ((X × ℕ) × Mem Y) X)
    (t : ((X × ℕ) × ℕ) × Mem Y) :=
  let a := c.run ((t.1.1.1,t.1.2),t.2)
  let y := run a.1
  (store t.2 t.1.2 y.1,a.2+y.2+1)

theorem expand (b : Code F X Y) (p : Code F X ℕ) (c : Code F ((X × ℕ) × Mem Y) X)
    (e : Code F (X × Mem Y) Y) (x : X) (d : ℕ) :
    let a := code b p c e
    let s := iterations (step (fun w => a.run (w,d)) c) (x,d)
      (fun _ => (b.run x).1) (p.run x).1
    a.run (x,d+1) = ((e.run (x,s.1)).1,
      2+((p.run x).2+((b.run x).2+1))+s.2+(e.run (x,s.1)).2) := by
  simp only [code,Code.run]
  rw [descend]
  simp only [Nat.zero_add]
  rfl

end

/-! An adaptive call uses the responses to earlier requests. Each recursive cost occurs with coefficient one. -/
theorem kids (r : Round X Y) (z : Y) (d : ℕ) (run : X → Y × ℕ)
    (c : Code F ((X × ℕ) × Mem Y) X) (A C : ℕ)
    (h : ∀ j, j < r.n → (c.run (r.ask z j)).1 = (r.sub j).arg ∧
      ((c.run (r.ask z j)).2:ℝ) ≤ A*r.fee)
    (ih : ∀ j, j < r.n → (run (r.sub j).arg).1 = (r.sub j).val ∧
      ((run (r.sub j).arg).2:ℝ) ≤ C*(r.sub j).time) (n : ℕ) (hn : n ≤ r.n) :
    let out := iterations (step run c) (r.arg,d) (fun _ => z) n
    out.1 = r.replies z n ∧
      (out.2:ℝ) ≤ 1+n*(A*r.fee+3)+C*∑ j ∈ range n, (r.sub j).time := by
  induction n with
  | zero =>
    simp [iterations,Round.replies]
    funext i
    simp [tab]
  | succ n u =>
    have a := h n hn
    have b := ih n hn
    have v := u (Nat.le_of_succ_le hn)
    dsimp only at v ⊢
    rw [iterations,v.1]
    unfold Round.ask at a
    simp only [step,a.1,b.1]
    refine ⟨tab_succ _ (fun j => (r.sub j).val) _,?_⟩
    rw [sum_range_succ]
    push_cast
    linarith only [a.2,b.2,v.2]

/-! One program for a mutually recursive family. The universal constant is chosen before induction, even when the second argument depends on the first answer. -/
section
variable {z : Y} {r : I → Round X Y}

theorem Built.paid (g : Built F z r)
    (blank : Fixed F (fun _ : X => z))
    (bills : ∀ i, (r i).Billed)
    (closed : ∀ i, (r i).Linked (Set.range fun j => (r j).root))
    (fuel : I → ℕ) (enough : ∀ i, (r i).root.height < fuel i) :
    Paid F (fun i => ((r i).arg,fuel i)) (fun i => (r i).root.val)
      (fun i => (r i).root.time) := by
  obtain ⟨B,b,hb⟩ := blank
  obtain ⟨p,P,hp⟩ := g.init
  obtain ⟨c,A,hc⟩ := g.ask
  obtain ⟨e,E,he⟩ := g.finish
  let C := B+P+2*A+E+10
  let a := code b p c e
  refine ⟨a,C,fun i => ?_⟩
  suffices ∀ d k, (r k).root.height < d →
      (a.run ((r k).arg,d)).1 = (r k).root.val ∧
      ((a.run ((r k).arg,d)).2:ℝ) ≤ C*(r k).root.time from this _ _ (enough i)
  intro d
  induction d with
  | zero => intros; omega
  | succ d ih =>
    intro k l
    have t := kids (r k) z d (fun w => a.run (w,d)) c A C
      (fun j u => hc ⟨k,⟨j,u⟩⟩) (by
        intro j u
        obtain ⟨⟨v,m⟩,lt⟩ := closed k j u
        dsimp only at m
        rw [← m] at lt ⊢
        exact ih v (by omega)) (r k).n le_rfl
    have x := expand b p c e (r k).arg d
    dsimp only at t x
    rw [show code b p c e = a from rfl,(hb _).1,(hp _).1] at x
    rw [x,t.1]
    refine ⟨(he k).1,?_⟩
    have bb : ((b.run (r k).arg).2:ℝ) ≤ B := Nat.cast_le.mpr (hb _).2
    have q := (he k).2
    unfold Round.endArg at q
    have m := mul_le_mul_of_nonneg_left (bills k) (Nat.cast_nonneg (α:=ℝ) C)
    have tb := g.budget k
    have w : ((r k).n:ℝ) ≤ 2 := by exact_mod_cast g.size k
    have vv := mul_le_mul_of_nonneg_right w
      (show 0 ≤ (A:ℝ)*(r k).fee+3 from by have := g.budget.nonneg k; positivity)
    have ab := le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) B) tb
    have tm := t.2
    dsimp only [C] at tm m ⊢
    push_cast at tm m ⊢
    linarith only [m,tb,ab,vv,bb,(hp k).2,q,tm]

/-! Dispatch from an executable tag. A mathematical partition of the domain needs a paid test on the actual argument. -/
theorem Built.test {p : I → Prop} [DecidablePred p]
    (g : Paid F (fun i => (r i).arg) (fun i => decide (p i)) (fun i => (r i).fee))
    (l : Built F z (fun i : {i // p i} => r i))
    (u : Built F z (fun i : {i // ¬ p i} => r i)) : Built F z r := by
  have b : Budget (fun i => (r i).fee) := by
    intro i
    by_cases h : p i
    · exact l.budget ⟨i,h⟩
    · exact u.budget ⟨i,h⟩
  refine ⟨b,?_,Paid.test b g l.init u.init,?_,?_⟩
  · intro i
    by_cases h : p i
    · exact l.size ⟨i,h⟩
    · exact u.size ⟨i,h⟩
  · let T := Tick fun i => (r i).n
    let a := fun k : T => (r k.1).ask z k.2.val
    have v := Paid.input (F:=F) (a:=a) (T:=fun k => (r k.1).fee)
    exact Paid.test (p:=fun k : T => p k.1) (b.pull Sigma.fst)
      (v.fst.fst.seq (g.pull Sigma.fst))
      (l.ask.pull (fun k : {k : T // p k.1} => ⟨⟨k.val.1,k.property⟩,k.val.2⟩))
      (u.ask.pull (fun k : {k : T // ¬ p k.1} => ⟨⟨k.val.1,k.property⟩,k.val.2⟩))
  · have v := Paid.input (F:=F) (a:=fun i => (r i).endArg z) (T:=fun i => (r i).fee)
    exact Paid.test b (v.fst.seq g) l.finish u.finish

theorem Built.pull {J : Type*} (h : Built F z r) (v : J → I) :
    Built F z (fun j => r (v j)) :=
  ⟨h.budget.pull v,fun _ => h.size _,h.init.pull v,
    h.ask.pull (fun j : Tick (fun a => (r (v a)).n) => ⟨v j.1,j.2⟩),h.finish.pull v⟩

theorem Built.split {J : Type*} {v : J → Round X Y}
    (l : Built F z r) (u : Built F z v) {t : X → Bool} (g : Fixed F t)
    (a : ∀ i, t (r i).arg = true) (b : ∀ j, t (v j).arg = false) :
    Built F z (Sum.elim r v) := by
  let p : I ⊕ J → Prop := fun x => t (Sum.elim r v x).arg = true
  let _ : DecidablePred p := fun _ => decEq _ _
  have d : Budget (fun x => (Sum.elim r v x).fee) := by
    rintro (i|j)
    · exact l.budget i
    · exact u.budget j
  refine Built.test (p:=p) ((g.paid _ d).congr (fun x => by simp [p])) ?_ ?_
  · have e (x : {x // p x}) : ∃ i, r i = Sum.elim r v x.val := by
      rcases x with ⟨i|j,h⟩
      · exact ⟨i,rfl⟩
      · simp [p,b] at h
    choose f hf using e
    rw [← funext hf]
    exact l.pull f
  · have e (x : {x // ¬ p x}) : ∃ j, v j = Sum.elim r v x.val := by
      rcases x with ⟨i|j,h⟩
      · simp [p,a] at h
      · exact ⟨j,rfl⟩
    choose f hf using e
    rw [← funext hf]
    exact u.pull f

/-! Terminal requests and requests with one child. The continuation reads the child's actual output from its charged cell. -/
theorem Built.zero (b : Budget fun i => (r i).fee) (h : ∀ i, (r i).n = 0)
    (e : Paid F (fun i => (r i).arg) (fun i => (r i).root.val) (fun i => (r i).fee)) :
    Built F z r := by
  refine ⟨b,fun i => by rw [h];decide,
    ((Fixed.num 0).paid _ b).congr (fun i => (h i).symm),
    ⟨.seq .fst .fst,0,?_⟩,Paid.input.fst.seq e⟩
  rintro ⟨i,j⟩
  have : j.val < (r i).n := j.isLt
  rw [h] at this
  omega

theorem Built.one (b : Budget fun i => (r i).fee) (h : ∀ i, (r i).n = 1)
    (a : Paid F (fun i => (r i).arg) (fun i => ((r i).sub 0).arg) (fun i => (r i).fee))
    (e : Paid F (fun i => ((r i).arg,((r i).sub 0).val))
      (fun i => (r i).root.val) (fun i => (r i).fee)) :
    Built F z r := by
  refine ⟨b,fun i => by rw [h];decide,
    ((Fixed.num 1).paid _ b).congr (fun i => (h i).symm),?_,?_⟩
  · have u := Paid.input (F:=F)
      (a:=fun k : Tick (fun i => (r i).n) => (r k.1).ask z k.2.val) (T:=fun k => (r k.1).fee)
    apply (u.fst.fst.seq (a.pull Sigma.fst)).congr
    rintro ⟨i,j⟩
    have : j.val < (r i).n := j.isLt
    rw [h] at this
    simp [show j.val = 0 by omega]
  · have x := Fixed.var (F:=F) (X:=X × Mem Y)
    refine (((x.fst.pair (x.snd.get (.num 0))).paid _ b).congr ?_).seq e
    intro i
    simp [Round.endArg,Round.replies,h]

/-! Sequential branching with two distinct calls. Only the second call receives the result of the first. -/
theorem Built.two (b : Budget fun i => (r i).fee) (h : ∀ i, (r i).n = 2)
    (a : Paid F (fun i => (r i).arg) (fun i => ((r i).sub 0).arg) (fun i => (r i).fee))
    (q : Paid F (fun i => ((r i).arg,((r i).sub 0).val))
      (fun i => ((r i).sub 1).arg) (fun i => (r i).fee))
    (e : Paid F (fun i => (((r i).arg,((r i).sub 0).val),((r i).sub 1).val))
      (fun i => (r i).root.val) (fun i => (r i).fee)) :
    Built F z r := by
  refine ⟨b,fun i => (h i).le,
    ((Fixed.num 2).paid _ b).congr (fun i => (h i).symm),?_,?_⟩
  · let T := Tick fun i => (r i).n
    let x := fun k : T => (r k.1).ask z k.2.val
    have t : Budget (fun k : T => (r k.1).fee) := b.pull Sigma.fst
    have v := Fixed.var (F:=F) (X:=(X × ℕ) × Mem Y)
    refine Paid.test (p:=fun k : T => k.2.val = 0) t ((v.fst.snd.eq (.num 0)).paid x t) ?_ ?_
    · let f := fun k : {k : T // k.2.val = 0} => k.val.1
      apply ((v.fst.fst.paid _ (b.pull f)).seq (a.pull f)).congr
      intro k
      rw [k.property]
    · let f := fun k : {k : T // ¬ k.2.val = 0} => k.val.1
      have w (k : {k : T // ¬ k.2.val = 0}) : k.val.2.val = 1 := by
        have g : k.val.2.val < (r k.val.1).n := k.val.2.isLt
        rw [h] at g
        have := k.property
        omega
      refine (((((v.fst.fst.pair (v.snd.get (.num 0))).paid _ (b.pull f))).congr ?_).seq
        (q.pull f)).congr ?_
      · intro k
        simp [Round.ask,Round.replies,w,f]
      · intro k
        rw [w k]
  · have x := Fixed.var (F:=F) (X:=X × Mem Y)
    have v := (x.fst.pair (x.snd.get (.num 0))).pair (x.snd.get (.num 1))
    refine ((v.paid _ b).congr ?_).seq e
    intro i
    simp [Round.endArg,Round.replies,h,tab]

end

/-! Interfaces for heterogeneous recursive calls. Each subroutine supplies executable dispatch, a strict descent and the budget of each call. -/
section
variable {z : Y} {P : Request X Y → Prop} {r : I → Request X Y}

def System (F : Type) [Field F] [DecidableEq F] (z : Y)
    (P : Request X Y → Prop) (r : I → Request X Y) :=
  ∃ a : I → Round X Y, Built F z a ∧ ∀ i, (a i).root = r i ∧
    (a i).Billed ∧ (a i).Linked P

namespace System

theorem pull {J : Type*} (g : System F z P r) (f : J → I) :
    System F z P (fun j => r (f j)) := by
  obtain ⟨a,h,k⟩ := g
  exact ⟨fun j => a (f j),h.pull f,fun j => k _⟩

theorem weaken {Q : Request X Y → Prop} (g : System F z P r) (u : ∀ x, P x → Q x) :
    System F z Q r := by
  obtain ⟨a,h,k⟩ := g
  exact ⟨a,h,fun i => ⟨(k i).1,(k i).2.1,fun j l =>
    ⟨u _ ((k i).2.2 j l).1,((k i).2.2 j l).2⟩⟩⟩

theorem split {J : Type*} {v : J → Request X Y}
    (l : System F z P r) (u : System F z P v) {t : X → Bool} (g : Fixed F t)
    (a : ∀ i, t (r i).arg = true) (b : ∀ j, t (v j).arg = false) :
    System F z P (Sum.elim r v) := by
  obtain ⟨s,k,f⟩ := l
  obtain ⟨w,h,p⟩ := u
  refine ⟨Sum.elim s w,k.split h g (fun i => ?_) (fun j => ?_),?_⟩
  · simp only [Round.arg,(f i).1,a]
  · simp only [Round.arg,(p j).1,b]
  · rintro (i|j)
    · exact f i
    · exact p j

theorem test {p : I → Prop} [DecidablePred p] {t : X → Bool} (g : Fixed F t)
    (q : ∀ i, t (r i).arg = decide (p i))
    (l : System F z P (fun i : {i // p i} => r i))
    (u : System F z P (fun i : {i // ¬p i} => r i)) :
    System F z P r := by
  let v : I → {i // p i} ⊕ {i // ¬p i} := fun i =>
    if h : p i then .inl ⟨i,h⟩ else .inr ⟨i,h⟩
  have e := (l.split u g (fun i => (q i).trans (decide_eq_true i.property))
    (fun j => (q j).trans (decide_eq_false j.property))).pull v
  convert e using 1
  funext i
  unfold v
  split <;> rfl

theorem close (s : System F z P r) (blank : Fixed F (fun _ : X => z))
    (closed : ∀ a, P a → a ∈ Set.range r) (fuel : I → ℕ)
    (enough : ∀ i, (r i).height < fuel i) :
    Paid F (fun i => ((r i).arg,fuel i)) (fun i => (r i).val)
      (fun i => (r i).time) := by
  obtain ⟨a,h,k⟩ := s.weaken closed
  have e : r = fun j => (a j).root := (funext fun j => (k j).1).symm
  subst r
  exact h.paid blank (fun i => (k i).2.1) (fun i => (k i).2.2) fuel enough

end System

end

/-! Local proof rules for constructing a closed program from leaves, adapters and two-child procedures. -/
section
variable {z : Y} {P : Request X Y → Prop} {r : I → Request X Y}
  {fee : I → ℝ}
namespace System

theorem zero (b : Budget fee) (h : ∀ i, fee i ≤ (r i).time)
    (e : Paid F (fun i => (r i).arg) (fun i => (r i).val) fee) :
    System F z P r := by
  let a := fun i => (⟨r i,0,fun _ => r i,fee i⟩ : Round X Y)
  refine ⟨a,Built.zero b (fun _ => rfl) e,fun i => ⟨rfl,?_,?_⟩⟩
  · simpa [a,Round.Billed] using h i
  · simp [a,Round.Linked]

theorem one (b : Budget fee) (q : I → Request X Y)
    (down : ∀ i, P (q i) ∧ (q i).height < (r i).height)
    (h : ∀ i, fee i + (q i).time ≤ (r i).time)
    (a : Paid F (fun i => (r i).arg) (fun i => (q i).arg) fee)
    (e : Paid F (fun i => ((r i).arg,(q i).val)) (fun i => (r i).val) fee) :
    System F z P r := by
  let v := fun i => (⟨r i,1,fun _ => q i,fee i⟩ : Round X Y)
  refine ⟨v,Built.one b (fun _ => rfl) a e,fun i => ⟨rfl,?_,fun _ _ => down i⟩⟩
  simpa [v,Round.Billed] using h i

theorem two (b : Budget fee) (l u : I → Request X Y)
    (down : ∀ i, P (l i) ∧ (l i).height < (r i).height)
    (more : ∀ i, P (u i) ∧ (u i).height < (r i).height)
    (h : ∀ i, fee i + ((l i).time + (u i).time) ≤ (r i).time)
    (a : Paid F (fun i => (r i).arg) (fun i => (l i).arg) fee)
    (q : Paid F (fun i => ((r i).arg,(l i).val)) (fun i => (u i).arg) fee)
    (e : Paid F (fun i => (((r i).arg,(l i).val),(u i).val)) (fun i => (r i).val) fee) :
    System F z P r := by
  let v := fun i => (⟨r i,2,fun j => if j = 0 then l i else u i,fee i⟩ : Round X Y)
  refine ⟨v,Built.two b (fun _ => rfl) a q e,fun i => ⟨rfl,?_,?_⟩⟩
  · simpa [v,Round.Billed,sum_range_succ] using h i
  · intro j _
    by_cases y : j = 0
    · simpa [v,y] using down i
    · simpa [v,y] using more i

end System
end

/-! Constant-time encodings for argument and response types of different procedures in a common recursive computation. -/
section

structure Port (F X A : Type) [Field F] [DecidableEq F] where
  put : X → A
  get : A → X
  send : Fixed F put
  read : Fixed F get
  back : ∀ x, get (put x) = x

namespace Port
variable {A B W : Type}

def product (p : Port F X A) (q : Port F Y B) : Port F (X × Y) (A × B) where
  put x := (p.put x.1,q.put x.2)
  get x := (p.get x.1,q.get x.2)
  send := (Fixed.left.seq p.send).pair (Fixed.right.seq q.send)
  read := (Fixed.left.seq p.read).pair (Fixed.right.seq q.read)
  back x := by simp [p.back,q.back]

theorem input (p : Port F X A) (x : I → X) {T : I → ℝ} (b : Budget T) :
    Paid F (fun i => p.put (x i)) x T :=
  (p.read.paid _ b).congr (fun _ => p.back _)

theorem paid (p : Port F X A) (q : Port F Y B)
    {x : I → X} {y : I → Y} {T : I → ℝ} (b : Budget T) (h : Paid F x y T) :
    Paid F (fun i => p.put (x i)) (fun i => q.put (y i)) T :=
  ((p.input x b).seq h).thenFixed q.send b

def identity : Port F X X :=
  ⟨id,id,Fixed.var,Fixed.var,fun _ => rfl⟩

def thenPort (p : Port F X A) (q : Port F A W) : Port F X W where
  put x := q.put (p.put x)
  get x := p.get (q.get x)
  send := p.send.seq q.send
  read := q.read.seq p.read
  back x := by rw [q.back,p.back]

def taggedL {y : Y} (blank : Fixed F (fun _ : X => y)) : Port F X (Bool × X × Y) where
  put x := (true,x,y)
  get u := u.2.1
  send := (Fixed.bit _).pair (Fixed.var.pair blank)
  read := Fixed.right.fst
  back _ := rfl

def taggedR {x : X} (blank : Fixed F (fun _ : Y => x)) : Port F Y (Bool × X × Y) where
  put y := (false,x,y)
  get u := u.2.2
  send := (Fixed.bit _).pair (blank.pair Fixed.var)
  read := Fixed.right.snd
  back _ := rfl

end Port

end

/-! Constant-size binary tags allow several different recursive routines to share the same dispatcher. Both alternatives contain constructible default handles. -/
section

structure Blank (F X : Type) [Field F] [DecidableEq F] where
  val : X
  init : Fixed F (fun _ : ℕ => val)

namespace Blank
theorem fixed (x : Blank F X) {Z : Type} : Fixed F (fun _ : Z => x.val) :=
  (Fixed.num 0).seq x.init

def nat : Blank F ℕ := ⟨0,Fixed.num _⟩
def bit : Blank F Bool := ⟨false,Fixed.bit _⟩
def nil : Blank F F := ⟨0,Fixed.lit _⟩
def pair (x : Blank F X) (y : Blank F Y) : Blank F (X × Y) :=
  ⟨(x.val,y.val),x.init.pair y.init⟩
def mem (x : Blank F X) : Blank F (Mem X) := ⟨fun _ => x.val,x.init.empty⟩

abbrev Box (X Y : Type) := Bool × X × Y

def box (x : Blank F X) (y : Blank F Y) : Blank F (Box X Y) := bit.pair (x.pair y)

end Blank

structure Two (F X Y U : Type) [Field F] [DecidableEq F] where
  l : Port F X U
  r : Port F Y U
  tag : U → Bool
  test : Fixed F tag
  left : ∀ x, tag (l.put x) = true
  right : ∀ y, tag (r.put y) = false

namespace Two
variable {A U : Type}
def join (x : Blank F X) (y : Blank F Y) : Two F X Y (Blank.Box X Y) :=
  ⟨Port.taggedL y.fixed,Port.taggedR x.fixed,Prod.fst,Fixed.left,fun _ => rfl,fun _ => rfl⟩

def through (a : Two F X Y A) (p : Port F A U) : Two F X Y U where
  l := a.l.thenPort p
  r := a.r.thenPort p
  tag x := a.tag (p.get x)
  test := p.read.seq a.test
  left x := by rw [Port.thenPort,p.back,a.left]
  right x := by rw [Port.thenPort,p.back,a.right]

end Two

namespace Port
variable {U V : Type}
def move (p : Port F X U) (q : Port F Y V) (r : Request X Y) : Request U V :=
  ⟨p.put r.arg,q.put r.val,r.height,r.time⟩
end Port

end

end NR53.Branch
