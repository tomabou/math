import NR53.CraneBound
import NR53.ReedList

/-! A difference of two suffixes is a single half-open interval. The list stores original axis indices. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve.Borders
open Finset Front Reserve.Bundle
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {i j k n m r s t b : ℕ} {x : I → X} {d e : Ids} {q : Mem Bool}
  {f g : ℕ → Bool} {a : (ℕ × ℕ) × Mem ℕ × Mem ℕ}
  {B : I → Index} {D : I → Ids} {S : I → Shelf}
  {v : Mem ℕ} {A : I → (ℕ × ℕ) × Mem ℕ × Mem ℕ}
  {P Q : I → ℕ → Bool} {K : I → ℕ}

def span (a : Lines) (f g : ℕ → Bool) (b : ℕ) := cut a g b - cut a f b

def strip (a : Lines) (f g : ℕ → Bool) (b : ℕ) : Shelf :=
  ((span a f g b,tab 0 (span a f g b) (fun r => a.2.2 (cut a f b + r))),fun _ => false)

theorem inside (h : Arranged a) (p : Suffix a f) (u : Suffix a g) (v : i < a.1.1) :
    cut a f b ≤ i ∧ i < cut a g b ↔
      b = stripe a i ∧ f (a.2.2 i) = true ∧ g (a.2.2 i) ≠ true := by
  rw [after_cut h p v,← not_le,after_cut h u v,ask_iff v,ask_iff v]
  constructor
  · rintro ⟨e,l⟩
    obtain ⟨t,y⟩ := e.resolve_left (fun w => l (.inl w))
    exact ⟨t,y,fun e => l (.inr ⟨t,e⟩)⟩
  rintro ⟨t,y,l⟩
  exact ⟨.inr ⟨t,y⟩,fun z => z.elim (fun z => z.ne t) (fun z => l z.2)⟩

theorem strip_read (v : i < span a f g b) :
    (strip a f g b).1.2 i = a.2.2 (cut a f b+i) :=
  tab_in 0 (fun r => a.2.2 (cut a f b + r)) v

theorem strip_lt (v : i < span a f g b) : cut a f b+i < a.1.1 := by
  unfold span at v
  have := cut_le a g b
  omega

theorem strip_simple (h : Arranged a) (f g : ℕ → Bool) (b : ℕ) :
    Simple (strip a f g b).1 := by
  intro i v j t e
  rw [strip_read v,strip_read t] at e
  exact Nat.add_left_cancel (h.inj _ (strip_lt v) _ (strip_lt t) e)

theorem strip_hit (h : Arranged a) (p : Suffix a f) (u : Suffix a g) :
    hit (strip a f g b) k ↔
      k < a.1.1 ∧ b = a.2.1 k ∧ f k = true ∧ g k ≠ true := by
  constructor
  · rintro ⟨r,v,rfl⟩
    change r < span a f g b at v
    rw [strip_read v]
    refine ⟨h.small _ (strip_lt v),(inside h p u (strip_lt v)).mp ?_⟩
    unfold span at v
    omega
  rintro ⟨l,t,y,z⟩
  obtain ⟨i,e,rfl⟩ := h.onto _ l
  have v := (inside h p u e (b:=b)).mpr ⟨t,y,z⟩
  have s : i-cut a f b < span a f g b := by unfold span;omega
  exact ⟨_,s,(strip_read s).trans (congrArg _ (Nat.add_sub_of_le v.1))⟩

/-! Enumerate only the differences, including empty ones. Charge each output slot once. -/
def gatherTo (a : Lines) (f g : ℕ → Bool) (n : ℕ) :=
  Bundle.expand (strip a f g) (n,id)

def collect (a : Lines) (f g : ℕ → Bool) := gatherTo a f g a.1.2

theorem gathered (h : Arranged a) (p : Suffix a f) (u : Suffix a g) (n : ℕ) :
    hit (gatherTo a f g n) k ↔
      k < a.1.1 ∧ a.2.1 k < n ∧ f k = true ∧ g k ≠ true := by
  rw [gatherTo,expand_hit]
  constructor
  · rintro ⟨b,⟨r,l,rfl⟩,y⟩
    obtain ⟨e,q,w⟩ := (strip_hit h p u).mp y
    exact ⟨e,q ▸ l,w⟩
  rintro ⟨l,b,w⟩
  exact ⟨_,⟨_,b,rfl⟩,(strip_hit h p u).mpr ⟨l,rfl,w⟩⟩

theorem collect_exact (a : Lines) (f g : ℕ → Bool) : Exact (collect a f g) :=
  expand_exact _ _

theorem collect_hit (h : Arranged a) (p : Suffix a f) (u : Suffix a g) :
    hit (collect a f g) k ↔ k < a.1.1 ∧ f k = true ∧ g k ≠ true := by
  rw [collect,gathered h p u]
  refine ⟨fun z => ⟨z.1,z.2.2⟩,fun z => ⟨z.1,?_,z.2⟩⟩
  obtain ⟨i,l,rfl⟩ := h.onto k z.1
  exact h.upper _ l

theorem gather_size (h : Arranged a) (p : Suffix a f) (u : Suffix a g) (n : ℕ) :
    (gatherTo a f g n).1.1 = ∑ j ∈ range n, span a f g j := by
  induction n with
  | zero => simp [gatherTo,Bundle.expand,NR53.Tape.fold,scan,blank]
  | succ n ih =>
    have q : ∀ i, occurs (strip a f g n).1 i → ¬hit (gatherTo a f g n) i := by
      intro i l z
      have eq := ((strip_hit h p u (b:=n) (k:=i)).mp l).2.1
      exact ((gathered h p u n).mp z).2.1.ne eq.symm
    change (full (gatherTo a f g n) (strip a f g n).1).1.1 = _
    rw [full_size (s:=gatherTo a f g n) (expand_exact ..) (strip_simple h f g n) q,ih,sum_range_succ]
    rfl

def rate (a : Lines) (f g : ℕ → Bool) (b : ℕ) := logFactor a.1.1 + span a f g b
def toll (a : Lines) (f g : ℕ → Bool) :=
  a.1.2 * logFactor a.1.1 + (collect a f g).1.1 + 1

theorem rate_sum (h : Arranged a) (p : Suffix a f) (u : Suffix a g) :
    (∑ j ∈ range a.1.2, rate a f g j) + 1 = toll a f g := by
  simp only [rate,toll,collect,gather_size h p u,sum_add_distrib,sum_const,
    card_range,smul_eq_mul]

/-! The input contains the two permutations and the source of the predicate. Each binary-search step reads one inverse position and one bucket. -/
section
variable {l : X → Lines} {p u : X → ℕ → Bool}

def Testable (F : Type) [Field F] [DecidableEq F] (p : X → ℕ → Bool) :=
  Fixed F (fun z : X × ℕ => p z.1 z.2)

theorem fixed_ask (r : Fixed F l) (t : Testable F p) :
    Fixed F (fun y : (X × ℕ) × ℕ => ask (l y.1.1) (p y.1.1) y.1.2 y.2) := by
  have w := Fixed.var (F:=F) (X:=(X × ℕ) × ℕ)
  have v := w.fst.fst.seq r
  have i := v.snd.snd.get w.snd
  have j := v.snd.fst.get i
  exact ((v.fst.fst.atMost w.snd).either (w.fst.snd.lt j)).either
    ((w.fst.snd.eq j).both ((w.fst.fst.pair i).seq t))

theorem paid_cut (r : Fixed F l) (t : Testable F p)
    (z : I → X × ℕ) (v : ∀ i, (logFactor (l (z i).1).1.1:ℝ) ≤ T i) :
    Paid F z (fun i => cut (l (z i).1) (p (z i).1) (z i).2) T := by
  have e : Budget (fun _ : I => (1:ℝ)) := fun _ => le_rfl
  exact (Bisect.paid (a:=z) (f:=fun i => ask (l (z i).1) (p (z i).1) (z i).2)
    e (Fixed.left.seq r).fst.fst
    ((fixed_ask r t).paid _ (fun _ => le_rfl))).mono fun i => (mul_one _).le.trans (v i)

/-! Charge the two bisectors and all inverse-permutation reads used to return one strip. -/
theorem paid_strip (r : Fixed F l) (t : Testable F p) (e : Testable F u)
    (z : I → X × ℕ)
    (v : ∀ i, (logFactor (l (z i).1).1.1:ℝ) ≤ T i)
    (w : ∀ i, (span (l (z i).1) (p (z i).1) (u (z i).1) (z i).2:ℝ) ≤ T i) :
    Paid F z (fun i => (strip (l (z i).1) (p (z i).1) (u (z i).1) (z i).2).1) T := by
  have h : Budget T := fun i => (Nat.one_le_cast.mpr (logFactor_pos _)).trans (v i)
  have a := paid_cut r t z v
  have b := paid_cut r e z v
  have m := (b.pair a).thenFixed (Fixed.left.dec Fixed.right) h
  have y := ((Fixed.left.seq r).snd.snd.paid z h).pair (a.pair m)
  have f := Fixed.var (F:=F) (X:=Mem ℕ × ℕ × ℕ)
  have g := Fixed.var (F:=F) (X:=(Mem ℕ × ℕ × ℕ) × ℕ)
  exact m.pair (y.seq (f.snd.snd.payTab (Fixed.num 0)
    (g.fst.fst.get (g.fst.snd.fst.inc g.snd)) _ h w))

/-! A single loop over the buckets. The code computes both search bounds inside the loop, without taking a table of endpoints as input. -/
theorem paid_collect (r : Fixed F l) (t : Testable F p) (e : Testable F u)
    (h : ∀ i, Arranged (l (x i))) (w : ∀ i, Suffix (l (x i)) (p (x i)))
    (y : ∀ i, Suffix (l (x i)) (u (x i)))
    (v : ∀ i, (toll (l (x i)) (p (x i)) (u (x i)):ℝ) ≤ T i) :
    Paid F x (fun i => collect (l (x i)) (p (x i)) (u (x i))) T := by
  let M := fun i => (l (x i)).1.2
  let G := fun i => gatherTo (l (x i)) (p (x i)) (u (x i))
  let R := fun i j => (rate (l (x i)) (p (x i)) (u (x i)) j:ℝ)
  have b : Budget T := fun i => (Nat.one_le_cast.mpr (Nat.succ_pos _)).trans (v i)
  have o (i j) : 1 ≤ R i j :=
    Nat.one_le_cast.mpr ((logFactor_pos _).trans (Nat.le_add_right _ _))
  have z (i) : (∑ j ∈ range (M i), R i j) ≤ (1:ℕ)*T i := by
    rw [Nat.cast_one,one_mul]
    unfold R M
    rw [← Nat.cast_sum]
    apply le_trans _ (v i)
    rw [← rate_sum (h i) (w i) (y i)]
    exact Nat.cast_le.mpr (Nat.le_succ _)
  apply Paid.amortized (s:=G) (n:=M) (U:=R) b (fun i j _ => o i j) 1 z
    (r.fst.snd.paid x b) (fixed_blank.paid _ b)
  let Z := fun j : Tick M => (x j.1,j.2.val)
  let B := fun j : Tick M => R j.1 j.2.val
  have c : Budget B := fun j => o _ _
  have g := Paid.input (F:=F) (T:=B) (a:=fun j => (Z j,G j.1 j.2.val))
  have a := paid_strip (T:=B) r t e Z
    (fun _ => Nat.cast_le.mpr (Nat.le_add_right _ _))
    (fun _ => Nat.cast_le.mpr (Nat.le_add_left _ _))
  exact Strand.paid_full c g.snd (g.fst.seq a)
    (fun _ => Nat.cast_le.mpr (Nat.le_add_left _ _))

end

end NR53.Reserve.Borders
