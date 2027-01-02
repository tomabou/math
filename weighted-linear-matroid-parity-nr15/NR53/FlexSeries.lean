import NR53.FlexCross
import NR53.Amortized
import NR53.FlexArray

/-! Constant cost of reading the two histograms and choosing a transfer. The membership mask itself is supplied separately and charged by length. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Held.Online.Flex
open Finset Sweep
open Windows.Pending (span)
variable {F X : Type} [Field F] [DecidableEq F]
  {n m k i j h r s t w l : ℕ} {B A : Grid F}
  {b o : Bool} {z y : Frame F} {d e : Offset F} {v : F} {q : Command F}
  {p u : Mem ℕ} {g : Mem Bool} {a : Ray F}
variable {I : Type*} {T : I → ℝ} {x : I → X}
  {n₁ m₁ r₁ t₁ w₁ : X → ℕ} {p₁ u₁ : X → Mem ℕ}
  {b₁ o₁ : X → Bool} {c₁ : X → Charts} {a₁ : X → Mem Bool}

theorem fixed_keep (h : Fixed F c₁) (r : Fixed F r₁) :
    Fixed F (fun x => keep (c₁ x) (r₁ x)) := by
  have d := h.snd.fst.get r
  exact (((h.fst.fst.get r).eq r).both ((Fixed.num 2).lt d.fst)).both
    (d.snd.fst.eq (h.snd.snd.get r).snd.fst)

theorem fixed_sendAt (h : Fixed F c₁) (o : Fixed F o₁) (r : Fixed F r₁) :
    Fixed F (fun x => sendAt (c₁ x) (o₁ x) (r₁ x)) := by
  have a := (h.fst.fst.get r).eq r
  have b := (h.fst.snd.get r).eq r
  exact o.branch ((a.both ((Fixed.num 2).lt (h.snd.fst.get r).fst)).both b.neg)
    ((b.both ((Fixed.num 2).lt (h.snd.snd.get r).fst)).both (fixed_keep h r).neg)

theorem fixed_freeAt (h : Fixed F c₁) (o : Fixed F o₁) (r : Fixed F r₁) :
    Fixed F (fun x => freeAt (c₁ x) (o₁ x) (r₁ x)) := by
  have z := h.fst.snd.get r
  have a := ((h.fst.fst.get r).eq r).both ((Fixed.num 2).lt (h.snd.fst.get r).fst).neg
  exact (a.both ((Fixed.num 2).lt (h.snd.snd.get z).fst)).both (o.either (fixed_keep h z))

theorem fixed_free (l : Fixed F t₁) (b : Fixed F b₁) (a : Fixed F w₁)
    (i : Fixed F n₁) (j : Fixed F r₁) :
    Fixed F (fun x => free F (t₁ x) (b₁ x) (w₁ x) (n₁ x) (r₁ x)) := by
  have z := Fixed.num (X:=X) (F:=F) 0
  exact Fixed.by_test (i.lt a)
    (fixed_plain l (.num 1) b i (Fixed.by_test (j.lt a) j z) (.lit 0))
    (Fixed.by_test (j.lt a) (fixed_plain l (.num 1) b j z (.lit 0))
      (fixed_plain l (.num 4) b z z (.lit 0)))

def allocation (w : ℕ) (o : Bool) (x : Charts) (r : ℕ) :=
  if sendAt x o r then if r < w then w else 0 else 0

def output (F : Type) [Field F] (t : ℕ) (b o : Bool) (w : ℕ) (x : Charts) (r : ℕ)
    (a : Mem Bool) :=
  if sendAt x o r then if r < w then send F t b o r a else idleAt F t b
  else if freeAt x o r then free F t b w r (otherAt x r) else idleAt F t b

theorem fixed_alloc (a : Fixed F w₁) (o : Fixed F o₁) (h : Fixed F c₁)
    (r : Fixed F r₁) : Fixed F (fun x => allocation (w₁ x) (o₁ x) (c₁ x) (r₁ x)) :=
  (fixed_sendAt h o r).branch (Fixed.by_test (r.lt a) a (.num 0)) (.num 0)

theorem fixed_output (l : Fixed F t₁) (b : Fixed F b₁) (o : Fixed F o₁)
    (a : Fixed F w₁) (h : Fixed F c₁) (r : Fixed F r₁) (e : Fixed F a₁) :
    Fixed F (fun x => output F (t₁ x) (b₁ x) (o₁ x) (w₁ x) (c₁ x) (r₁ x) (a₁ x)) := by
  have z := Fixed.lit (X:=X) (F:=F) 0
  have d := fixed_plain l (.num 4) b (.num 0) (.num 0) z
  have y := fixed_word l (.num 0) b o r (.num 0) z ((z.pair z).pair (z.pair z)) e
  exact (fixed_sendAt h o r).branch (Fixed.by_test (r.lt a) y d)
    ((fixed_freeAt h o r).branch (fixed_free l b a r (h.snd.fst.get r).snd.snd) d)

theorem output_eq {x : Charts} :
    output F t b o w x r (mask (allocation w o x r) (basisOf x.1.1 x.1.2 o) r) =
      action F t b o w x r := by
  unfold output allocation action wholePart;split_ifs <;> rfl

/-! Charge the full mask length precisely when emitting a whole-part transfer. A local or neutral instruction needs no such array. -/
theorem paid_action (l : Fixed F t₁) (b : Fixed F b₁) (o : Fixed F o₁)
    (a : Fixed F w₁) (h : Fixed F c₁) (r : Fixed F r₁)
    (x : I → X) (v : Budget T)
    (e : ∀ i, (allocation (w₁ (x i)) (o₁ (x i)) (c₁ (x i)) (r₁ (x i)):ℝ) ≤ T i) :
    Paid F x (fun i => action F (t₁ (x i)) (b₁ (x i)) (o₁ (x i)) (w₁ (x i))
      (c₁ (x i)) (r₁ (x i))) T := by
  have y := Fixed.var (F:=F) (X:=X × ℕ)
  have p := o.branch h.fst.fst h.fst.snd
  have k := ((y.fst.seq p).get y.snd).eq (y.fst.seq r)
  have m := (fixed_alloc a o h r).payTab (.bit false) k x v e
  have z := Fixed.var (F:=F) (X:=X × Mem Bool)
  have g := fixed_output (z.fst.seq l) (z.fst.seq b) (z.fst.seq o)
    (z.fst.seq a) (z.fst.seq h) (z.fst.seq r) z.snd
  exact ((Paid.input.pair m).thenFixed g v).congr (fun _ => output_eq)

theorem alloc_eq {x : Charts} :
    allocation w o x r = if tag (action F t b o w x r) = 0 then w else 0 := by
  unfold allocation action wholePart free
  split_ifs <;> first | rfl | simp_all [tag,word,send,idleAt,plain,releasePair]

def work (n w : ℕ) (o : Bool) (x : Charts) :=
  1 + ∑ i ∈ range n, (1 + allocation w o x i)

theorem work_ge (n w : ℕ) (o : Bool) (x : Charts) : n+1 ≤ work n w o x := by
  simp [work,sum_add_distrib];omega

theorem work_eq (n w : ℕ) (o : Bool) (x : Charts) :
    work n w o x = n+1 + #((range n).filter (fun i => tag (action F t b o w x i) = 0))*w := by
  simp only [work,sum_add_distrib,sum_const,card_range,smul_eq_mul,mul_one,
    alloc_eq (F:=F) (t:=t) (b:=b),← sum_filter]
  omega

/-! The amortized loop includes all scalar checks, allocation, per-cell work, and writes of a tape of transfer instructions. -/
theorem paid_line (l : Fixed F t₁) (b : Fixed F b₁) (o : Fixed F o₁)
    (a : Fixed F w₁) (h : Fixed F c₁) (q : Fixed F n₁)
    (x : I → X) (v : Budget T)
    (e : ∀ i, (work (n₁ (x i)) (w₁ (x i)) (o₁ (x i)) (c₁ (x i)):ℝ) ≤ T i) :
    Paid F x (fun i => densify (n₁ (x i))
      (action F (t₁ (x i)) (b₁ (x i)) (o₁ (x i)) (w₁ (x i)) (c₁ (x i)))) T := by
  let S := fun i j => allocation (w₁ (x i)) (o₁ (x i)) (c₁ (x i)) j
  let V := fun i j => 1 + (S i j : ℝ)
  have r (i) (j) : 1 ≤ V i j := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have t (i) : (∑ j ∈ range (n₁ (x i)), V i j) ≤ (1:ℕ)*T i := by
    rw [Nat.cast_one,one_mul]
    apply le_trans _ (e i)
    simp only [V,S,work,Nat.cast_add,Nat.cast_one,Nat.cast_sum]
    exact le_add_of_nonneg_left zero_le_one
  let J := Tick (fun i => n₁ (x i))
  have y := Fixed.var (F:=F) (X:=X × ℕ)
  have z := fixed_plain (F:=F) (X:=X) (.num 0) (.num 4) (.bit true) (.num 0) (.num 0) (.lit 0)
  apply build (n:=fun i => n₁ (x i)) (U:=V) v (fun i j _ => r i j) 1 t (q.paid x v) (z.paid x v)
  exact paid_action (y.fst.seq l) (y.fst.seq b) (y.fst.seq o) (y.fst.seq a) (y.fst.seq h)
    y.snd (fun j : J => (x j.1,j.2.val)) (fun j => r j.1 j.2.val)
    (fun _ => le_add_of_nonneg_left zero_le_one)

theorem paid_tables (n : Fixed F n₁) (m : Fixed F m₁) (p : Fixed F p₁) (u : Fixed F u₁)
    (x : I → X) (v : Budget T) (l : ∀ i, (n₁ (x i):ℝ) ≤ T i) :
    Paid F x (fun i => tables (n₁ (x i)) (m₁ (x i)) (p₁ (x i)) (u₁ (x i))) T :=
  ((p.pair u).paid x v).pair ((paid_counts m n p x v l).pair (paid_counts m n u x v l))

end NR53.Held.Online.Flex
