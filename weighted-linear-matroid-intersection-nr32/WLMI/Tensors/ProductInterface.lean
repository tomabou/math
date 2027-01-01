import WLMI.History.Interpreter
import WLMI.WeightBits.Bridge
import WLMI.Uniformity.TwinStatic

/-! # The coefficient ring of a circuit parameterized by the alphabet

All constant generators are scalar programs. Every claim of computability
has a cost, including the interpolation nodes, powers and reciprocals.
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Weave
open Function Finset Model Model.Build WLMI.Flag
variable {K X Y Z W : Type} [Field K] [DecidableEq K] {l m n h t u v d : ℕ}

abbrev Good (K : Type) [Field K] (l : ℕ) := {s : Alphabet K l // Distinct s}
open Twin (World arrRel scalarRel)

/-- A single point comprises a field with its arithmetic and a valid alphabet.
The phantom tag lets a tensor circuit keep its original scalar index. -/
structure Sample (_tag : Type) (l : ℕ) where
  w : World
  val : Alphabet w.El l
  property : Distinct val

abbrev R (K : Type) (l : ℕ) := (s : Sample K l) → s.w.El

abbrev ScalarFamily (l t : ℕ) :=
  Twin.Common (X:=Twin.arr l) (Y:=Twin.scalar) (arrRel l) scalarRel t

/-- Finite scalar expressions in the fixed local alphabet. The final table
generator may expand this witness once, before the uniform slot search.
Its size is independent of the search allocation. -/
inductive ScalarExpr : R K l → Prop
  | zero : ScalarExpr 0
  | one : ScalarExpr 1
  | read (i : Fin l) : ScalarExpr (fun s => s.val i)
  | mul {x y : R K l} : ScalarExpr x → ScalarExpr y → ScalarExpr (x*y)
  | add {x y : R K l} : ScalarExpr x → ScalarExpr y → ScalarExpr (x+y)
  | sub {x y : R K l} : ScalarExpr x → ScalarExpr y → ScalarExpr (x-y)
  | inv {x : R K l} : ScalarExpr x → ScalarExpr (fun s => (x s)⁻¹)

def Ready (x : R K l) (b : ℕ) : Prop :=
  ∃ p : ScalarFamily l b, ScalarExpr x ∧ ∀ s : Sample K l, p.val s.w s.val = x s

variable {x y : R K l}

theorem Ready.mono (p : Ready x t) (h : t ≤ u) : Ready x u := by
  obtain ⟨a,ca,hf⟩ := p
  exact ⟨a.limit h,ca,hf⟩

theorem Ready.zero : Ready (0:R K l) 2 :=
  ⟨⟨fun _ _ => 0,fun _ => atom .kzero,fun _ _ _ => .atom .kzero⟩,.zero,fun _ => rfl⟩
theorem Ready.one : Ready (1:R K l) 2 :=
  ⟨⟨fun _ _ => 1,fun _ => atom .kone,fun _ _ _ => .atom .kone⟩,.one,fun _ => rfl⟩

theorem Ready.mul (p : Ready x t) (q : Ready y u) : Ready (x*y) (t+u+3) := by
  obtain ⟨a,ca,hf⟩ := p
  obtain ⟨b,cb,hg⟩ := q
  exact ⟨⟨fun w v => a.val w v * b.val w v,fun w => kmul (a.impl w) (b.impl w),
    fun i j r => .seq (.pair (a.twins i j r) (b.twins i j r)) (.atom .kmul)⟩,ca.mul cb,
    fun s => congrArg₂ (· * ·) (hf s) (hg s)⟩

theorem Ready.add (p : Ready x t) (q : Ready y u) : Ready (x+y) (t+u+3) := by
  obtain ⟨a,ca,hf⟩ := p
  obtain ⟨b,cb,hg⟩ := q
  exact ⟨⟨fun w v => a.val w v + b.val w v,fun w => kadd (a.impl w) (b.impl w),
    fun i j r => .seq (.pair (a.twins i j r) (b.twins i j r)) (.atom .kadd)⟩,ca.add cb,
    fun s => congrArg₂ (· + ·) (hf s) (hg s)⟩

theorem Ready.sub (p : Ready x t) (q : Ready y u) : Ready (x-y) (t+u+3) := by
  obtain ⟨a,ca,hf⟩ := p
  obtain ⟨b,cb,hg⟩ := q
  exact ⟨⟨fun w v => a.val w v - b.val w v,fun w => ksub (a.impl w) (b.impl w),
    fun i j r => .seq (.pair (a.twins i j r) (b.twins i j r)) (.atom .ksub)⟩,ca.sub cb,
    fun s => congrArg₂ (· - ·) (hf s) (hg s)⟩

theorem Ready.inv (p : Ready x t) : Ready (fun s => (x s)⁻¹) (t+2) := by
  obtain ⟨a,ca,hf⟩ := p
  exact ⟨⟨fun w v => (a.val w v)⁻¹,fun w => (a.impl w).seq (atom .kinv),
    fun i j r => .seq (a.twins i j r) (.atom .kinv)⟩,ca.inv,fun s => congrArg Inv.inv (hf s)⟩

theorem Ready.read (i : Fin l) :
    Ready (fun s : Sample K l => s.val i) 7 :=
  ⟨⟨fun _ x => x i,fun _ => Build.read (atom .copy) (atom (.index i)),
    fun _ _ _ => .seq (.pair (.atom .copy) (.atom (.index i))) (.atom .read)⟩,.read i,
    fun _ => rfl⟩

theorem Ready.pow (p : Ready x t) (n : ℕ) : Ready (x^n) (2+n*(t+3)) := by
  induction n with
  | zero => simpa using (Ready.one (K:=K) (l:=l))
  | succ n ih => rw [pow_succ,Nat.succ_mul]; exact (ih.mul p).mono (by omega)

theorem Ready.sum {f : X → R K l} (p : ∀ i, Ready (f i) t) (S : Finset X) :
    Ready (∑ i ∈ S, f i) (2+S.card*(t+3)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (Ready.zero (K:=K) (l:=l))
  | @insert i S hi ih =>
    rw [sum_insert hi,card_insert_of_notMem hi,Nat.succ_mul]
    exact ((p i).add ih).mono (by omega)

def shade (w : Word l) : R K l := fun s => letter s.val w

theorem ready_shade (w : Word l) : Ready (shade w : R K l) (2+l*10) := by
  let b : Fin l → R K l := fun i s => if w i then s.val i else 0
  have hb (i) : Ready (b i) 7 := by
    by_cases h : w i = true
    · simpa only [b,h,ite_true] using (Ready.read (K:=K) i)
    · simp only [b,h]
      exact Ready.zero.mono (by decide)
  have he : shade (K:=K) w = ∑ i, b i := by
    ext s; simp only [shade,letter,sumRange_eq,Finset.sum_apply,b]
  rw [he]
  simpa using (Ready.sum hb univ)

theorem palette (hn : n ≤ 2^l) :
    ∃ a : Fin n → R K l, (∀ i, Ready (a i) (2+l*10)) ∧
      ∀ s, Injective (fun i => a i s) := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α:=Fin n) (β:=Word l)
    (by rw [Fintype.card_fin,word_card]; exact hn)
  exact ⟨_,fun i => ready_shade (f i),fun s => s.property.comp f.injective⟩

end WLMI.Weave
end

/-! # Common costed product interface over arbitrary fields -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Weave
open Function Finset Model Model.Build WLMI.Flag
variable {K X Y Z W : Type} [Field K] [DecidableEq K] {l m n h t u v d : ℕ}
variable {F : Type*} [CommRing F]
open scoped Classical
variable {I J M L : Type}
open Matrix
variable {a b c e : ℕ}

variable {p q x y z r i j k s : ℕ}

variable {w : ℕ}

open Twin (World Link)

structure Product (K : Type) [Field K] [DecidableEq K] (l m n w t : ℕ) where
  call : Alphabet K l × Tab K m n × Tab K n w → Tab K m w
  code : Build K call t
  ok : ∀ s : Good K l, ∀ x y, call (s.val,x,y) = MM.mul x y

def Product.limit (P : Product K l m n w t) (h : t ≤ u) : Product K l m n w u :=
  ⟨P.call,P.code.limit h,P.ok⟩

mirror_record WLMI.Weave.Product
mirror_code WLMI.Weave.Product.limit
structure CommonProduct (l m n w t : ℕ) where
  get : ∀ a : World, Product a.El l m n w t
  paired : ∀ (a b : World) (R : Link a.El b.El),
    Twin.Records.WLMI.Weave.Product R (get a) (get b)
  /-- Preserved by product selection and every limit. At every real product
  one operand has bounded height. The same holds for the argument of an
  inverse. This applies to every erased input, including failed trials. -/
  real_control : ∃ b ≤ 2*t+1, ∀ x,
    ∀ e ∈ (History.observe (Twin.tree (get (Twin.world ℚ)).code.program) x).events,
      e.1 ≠ .nmul → WeightBits.Guard b e.1 e.2

  /-- Prefix form, independent of the product's published time. For each
  occurrence, the exponent only charges preceding observed instructions. -/
  real_prefix : ∀ x L e R,
    (History.observe (Twin.tree (get (Twin.world ℚ)).code.program) x).events = L ++ e :: R →
      e.1 ≠ .nmul → WeightBits.Guard (2*L.length+1) e.1 e.2

def CommonProduct.limit (p : CommonProduct l m n w t) (h : t ≤ u) :
    CommonProduct l m n w u :=
  ⟨fun a => (p.get a).limit h,
    fun a b R => Twin.Proofs.WLMI.Weave.Product.limit R _ _ (p.paired a b R) h,
    by
      obtain ⟨b,hb,he⟩ := p.real_control
      exact ⟨b,by omega,he⟩,
    p.real_prefix⟩

def JointFast (l J D : ℕ) : Prop :=
  ∀ {m n w : ℕ}, 1 ≤ m → 1 ≤ n → 1 ≤ w → m ≤ 2^J → n ≤ 2^J →
    w^200 ≤ m^93 → w^2 ≤ n →
    Nonempty (CommonProduct l m n w (J^D*(m*n))) ∧
    Nonempty (CommonProduct l m w n (J^D*(m*n)))

end WLMI.Weave
end
