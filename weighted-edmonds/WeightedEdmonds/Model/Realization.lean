import WeightedEdmonds.Algorithm.Binary
import WeightedEdmonds.Model.Extension

/-
Pair coding for rational functions over the physical field.
Every operation reconstructs the canonical monic-denominator pair,
including when a zero element is inverted.
-/

noncomputable section
namespace UCost.RCost.Physical
open Polynomial GCDMonoid
open scoped Classical

variable {J : Type} {K : J → Type} [∀ i, Field (K i)] {X : Type} {χ : X → J} {E : Tape K χ} {a b : (x : X) → RatFunc (K (χ x))}

export _root_.RCost.Physical (embed height representation fraction fraction_add fraction_mul fraction_neg fraction_inv)

structure Data (E : Tape K χ) (a : (x : X) → RatFunc (K (χ x))) : Prop where
  num : Dense E (fun x => (a x).num)
  den : Dense E (fun x => (a x).denom)

namespace Data

theorem code (h : Data E a) : P E (fun x => representation (a x)) :=
  h.num.code.pair h.den.code

theorem congr (h : Data E a) (he : ∀ x, a x = b x) : Data E b := (funext he) ▸ h

theorem of_code (h : P E (fun x => representation (a x))) (hb : Bits E (fun x => height (a x))) :
    Data E a := by
  have hs : Small E (fun x => height (a x)) := by
    unfold UCost.Small
    rw [← E.plain trivial (fun _ _ => rfl)]
    exact hb
  exact ⟨Dense.of_code h.fst (hs.mono fun _ => (le_max_left ..).trans (Nat.le_add_right ..)),
    Dense.of_code h.snd (hs.mono fun _ => (le_max_right ..).trans (Nat.le_add_right ..))⟩

theorem polynomial {p : (x : X) → Polynomial (K (χ x))} (hp : Dense E p) :
    Data E (fun x => embed (p x)) :=
  ⟨hp.congr fun _ => (RatFunc.num_algebraMap _).symm,
    Dense.one.congr fun _ => (RatFunc.denom_algebraMap _).symm⟩

theorem zero : Data E (fun x => (0 : RatFunc (K (χ x)))) :=
  (polynomial Dense.zero).congr fun _ => map_zero _

theorem one : Data E (fun x => (1 : RatFunc (K (χ x)))) :=
  (polynomial Dense.one).congr fun _ => map_one _

theorem frac {p q : (x : X) → Polynomial (K (χ x))} (hp : Dense E p) (hq : Dense E q) :
    Data E (fun x => fraction (p x) (q x)) := by
  have hg := hp.gcd hq
  have hp' := hp.div hg
  have hq' := hq.div hg
  have ha := Dense.C hq'.lead.inv
  refine ⟨(ha.mul hp').congr (fun _ => (RatFunc.num_div _ _).symm),?_⟩
  apply Dense.split hq.eq_zero
  · intro Y σ D e h
    exact Dense.one.congr fun y => by simp [fraction,h y]
  · intro Y σ D e h
    exact ((ha.mul hq').comp e).congr fun y => (RatFunc.denom_div _ (h y)).symm

theorem neg (h : Data E a) : Data E (fun x => -a x) :=
  (frac h.num.neg h.den).congr fun _ => fraction_neg _

theorem inv (h : Data E a) : Data E (fun x => (a x)⁻¹) :=
  (frac h.den h.num).congr fun _ => fraction_inv _

theorem add (h : Data E a) (g : Data E b) : Data E (fun x => a x + b x) :=
  (frac ((h.num.mul g.den).add (h.den.mul g.num)) (h.den.mul g.den)).congr
    fun _ => fraction_add ..

theorem mul (h : Data E a) (g : Data E b) : Data E (fun x => a x * b x) :=
  (frac (h.num.mul g.num) (h.den.mul g.den)).congr fun _ => fraction_mul ..

theorem test (h : Data E a) : B E (fun x => a x = 0) :=
  h.num.eq_zero.congr fun _ => RatFunc.num_eq_zero_iff

end Data
end UCost.RCost.Physical

end

/-! Uniform realization of the working field by one program over all
physical fields. The characteristic index is not an input. -/
noncomputable section
namespace UCost.RCost.Physical

variable {J : Type} (K : J → Type) [∀ i, Field (K i)]

instance work : Work (fieldSpec K) where
  field i := _root_.RCost.Physical.work (K i)
  cz := Data.zero.code
  co := Data.one.code
  cg hn := (Data.polynomial (Dense.X_pow hn)).code
  cn hp hb := (Data.of_code hp hb).neg.code
  ci hp hb := (Data.of_code hp hb).inv.code
  ct hp hb := (Data.of_code hp hb).test
  ca hp hb hq hd := ((Data.of_code hp hb).add (Data.of_code hq hd)).code
  cm hp hb hq hd := ((Data.of_code hp hb).mul (Data.of_code hq hd)).code

def scalarMap (i : J) : K i →+* RatFunc (K i) := _root_.RCost.Physical.scalarMap (K i)

theorem lift : Lift (fieldSpec K) (scalarMap K) where
  code {X χ E a} ha := (Data.polynomial (Dense.C (show Scalar E a from ha))).code
  height i a := by
    change height (embed (Polynomial.C a)) ≤ 0 + 2
    rw [_root_.RCost.Physical.height_embed,Polynomial.natDegree_C]

end UCost.RCost.Physical

end

/-!
# A common representation of constants and proper rational functions

The machine uses plain field arithmetic whenever all operands are constants.
Nonconstant operands carry the full normalized numerator and denominator.
The tag is a computed equality test on a rational function.
-/
noncomputable section
set_option autoImplicit false

namespace UCost.RCost.Mixed
open scoped Classical
open _root_.RCost.Physical

variable {F : Type} [Field F]

def direct {F : Type} (z : F) : Val F := .pair (.nat 1) (.fld z)
def wrapped (z : RatFunc F) : Val F := .pair (.nat 0) (representation z)
def coord (z : RatFunc F) : F := z.num.coeff 0
def Plain (z : RatFunc F) : Prop := scalarMap F (coord z) = z
def tagged (z : RatFunc F) : Val F :=
  if Plain z then direct (coord z) else wrapped z

theorem coord_scalar (x : F) : coord (scalarMap F x) = x := by
  change (embed (Polynomial.C x)).num.coeff 0 = x
  rw [RatFunc.num_algebraMap]
  simp

theorem tagged_scalar (x : F) : tagged (scalarMap F x) = direct x := by
  rw [tagged,Plain,coord_scalar,if_pos rfl]

theorem tagged_cover (z : RatFunc F) :
    (tagged z).height (fun _ => 0) ≤ height z := by
  have h : 1 ≤ height z := by unfold height; omega
  rw [tagged]; split
  · exact max_le h (Nat.zero_le _)
  · exact max_le h (cover z)

/-- The first n positive natural numbers are nonzero in F. -/
def Fresh (F : Type) [Field F] (n : ℕ) : Prop :=
  ∀ i : Fin n, ((i.val+1 : ℕ) : F) ≠ 0

def exactNode (F : Type) [Field F] (n : ℕ) : RatFunc F :=
  if Fresh F n then scalarMap F (n : F) else node n

theorem fresh_zero (F : Type) [Field F] : Fresh F 0 := fun i => Fin.elim0 i

theorem Fresh.different {n m : ℕ} (hf : Fresh F n) (h : m < n) :
    (m : F) ≠ (n : F) := by
  intro he
  have ht : ((n-m : ℕ) : F) ≠ 0 := by
    have := hf ⟨n-m-1,by omega⟩
    rwa [show n-m-1+1 = n-m by omega] at this
  exact ht (by rw [Nat.cast_sub h.le,he,sub_self])

theorem scalar_ne_node (a : F) (n : ℕ) (hn : ¬ Fresh F n) :
    scalarMap F a ≠ node n := by
  intro h
  have ht := congrArg (fun z : RatFunc F => z.num.natDegree) h
  change (embed (Polynomial.C a)).num.natDegree =
    (embed (Polynomial.X^n : Polynomial F)).num.natDegree at ht
  simp only [embed,RatFunc.num_algebraMap,Polynomial.natDegree_C,
    Polynomial.natDegree_X_pow] at ht
  exact hn (ht ▸ fresh_zero F)

theorem exactNode_injective (F : Type) [Field F] : Function.Injective (exactNode F) := by
  intro n m he
  rw [exactNode,exactNode] at he
  split_ifs at he with a b b
  · have e := (scalarMap F).injective he
    rcases lt_trichotomy n m with h|h|h
    · exact (b.different h e).elim
    · exact h
    · exact (a.different h e.symm).elim
  · exact (scalar_ne_node _ _ b he).elim
  · exact (scalar_ne_node _ _ a he.symm).elim
  · exact node_injective he

theorem exactNode_height (F : Type) [Field F] (i : ℕ) :
    height (exactNode F i) ≤ i+2 := by
  rw [exactNode]; split
  · change height (embed (Polynomial.C (i : F))) ≤ _
    rw [height_embed,Polynomial.natDegree_C]
    omega
  · exact height_node i

end UCost.RCost.Mixed

end

/-! One index is reserved for measured rational arithmetic. Each other index
has height-zero physical atoms and an implementation of its infinite extension. -/
noncomputable section
set_option autoImplicit false

namespace UCost.RCost.Mixed

open scoped Classical
variable {J : Type} (K : J → Type) [∀ j, Field (K j)]

def base : Option J → Type
  | none => ℚ
  | some i => K i

def aux : Option J → Type
  | none => ℚ
  | some i => RatFunc (K i)

def model : Spec where
  I := Option J
  K := base K
  k := aux K
  physical
    | none => inferInstanceAs (Field ℚ)
    | some i => inferInstanceAs (Field (K i))
  working
    | none => inferInstanceAs (Field ℚ)
    | some i => inferInstanceAs (Field (RatFunc (K i)))
  H
    | none => _root_.RCost.Rational.height
    | some _ => fun _ => 0

def standard : ∀ i, Cost.Work ((model K).H i) ((model K).k i)
  | none => _root_.RCost.Rational.work
  | some i => _root_.RCost.Physical.work (K i)

def output : ∀ i, (model K).k i → Val ((model K).K i)
  | none => direct
  | some _ => tagged

def ground : ∀ i, (model K).K i →+* (model K).k i
  | none => RingHom.id ℚ
  | some i => _root_.RCost.Physical.scalarMap (K i)

def sample : ∀ i, ℕ → (model K).k i
  | none => Nat.cast
  | some i => exactNode (K i)

def platform (i : (model K).I) : Cost.Work ((model K).H i) ((model K).k i) where
  __ := standard K i
  repr := output K i
  node := sample K i
  injective := by
    cases i with
    | none => exact _root_.RCost.Rational.work.injective
    | some j => exact exactNode_injective (K j)
  cover a := by
    cases i with
    | none =>
      apply max_le _ le_rfl
      change 1 ≤ max (nb (a : ℚ).num.natAbs) (nb a.den)
      exact le_trans (Nat.succ_le_succ (Nat.zero_le _)) (le_max_left ..)
    | some _ => exact tagged_cover _
  grid := by
    cases i with
    | none => exact _root_.RCost.Rational.height_grid
    | some j => exact exactNode_height (K j)

def Constant (i : (model K).I) (a : (model K).k i) := ∃ v, ground K i v = a

theorem none_constant (a : (model K).k none) : Constant K none a := ⟨a,rfl⟩

theorem encoded (i : (model K).I) (a : (model K).K i) :
    (platform K i).repr (ground K i a) = direct a := by
  cases i
  · rfl
  · exact tagged_scalar _

theorem flagged (i : (model K).I) (a : (model K).k i) :
    ((platform K i).repr a).fst = Cost.Val.flag (Constant K i a) := by
  by_cases h : Constant K i a
  · rw [Cost.Val.flag, if_pos h]
    obtain ⟨v,rfl⟩ := h
    rw [encoded]; rfl
  rw [Cost.Val.flag, if_neg h]
  cases i with
  | none => exact (h (none_constant K a)).elim
  | some i =>
    have hf : ¬ Plain (a : RatFunc (K i)) := fun hh => h ⟨_,hh⟩
    change (tagged (a : RatFunc (K i))).fst = _
    rw [tagged,if_neg hf]
    rfl

theorem ground_height (i : (model K).I) (a : (model K).K i) :
    (platform K i).ht (ground K i a) ≤ (model K).H i a + 2 := by
  cases i with
  | none => exact Nat.le_add_right ..
  | some i =>
    change _root_.RCost.Physical.height (_root_.RCost.Physical.embed
      (Polynomial.C (a : K i))) ≤ 0 + 2
    rw [_root_.RCost.Physical.height_embed,Polynomial.natDegree_C]

end UCost.RCost.Mixed

end

/-! Translation between tagged values and canonical rational functions
uses only bounded polynomial arithmetic on the proper-extension branch. -/
noncomputable section
set_option autoImplicit false

namespace UCost.RCost.Mixed
open scoped Classical
open UCost.RCost.Physical

variable {J : Type} {K : J → Type} [∀ i, Field (K i)]
    {X : Type} {χ : X → J} {E : Tape K χ}
    {a : (x : X) → RatFunc (K (χ x))}

theorem charge (h : Data E a) : P E (fun x => tagged (a x)) := by
  have hc : Scalar E (fun x => coord (a x)) := h.num.coeff (.const 0)
  have v := Data.polynomial (Dense.C hc)
  have b : B E (fun x => Plain (a x)) := (v.add h.neg).test.congr
    fun x => by rw [← sub_eq_add_neg,sub_eq_zero]; rfl
  unfold tagged
  exact P.branch b ((P.lit 1).pair hc.code) ((P.lit 0).pair h.code)

theorem discharge (h : P E (fun x => tagged (a x)))
    (hb : Bits E (fun x => height (a x))) : Data E a := by
  have b : B E (fun x => Plain (a x)) := h.fst.congr
    (fun x => by simp only [tagged,Cost.Val.flag]; split <;> rfl)
  apply Data.of_code _ hb
  apply P.split b
  · intro Y σ D e hs
    have hc : Scalar D (fun y => coord (a (σ y))) :=
      (h.snd.comp e).congr fun y => by rw [tagged,if_pos (hs y)]; rfl
    exact (Data.polynomial (Dense.C hc)).code.congr fun y => congrArg representation (hs y)
  · intro Y σ D e hs
    exact (h.snd.comp e).congr fun y => by rw [tagged,if_neg (hs y)]; rfl

/-- Restricting to indices with height-zero physical atoms. -/
def restricted (E : Env (model K) (some ∘ χ)) : Tape K χ where
  size := E.size
  bits := E.bits
  le := E.le
  data := E.data
  fiber x _ _ := E.fiber x trivial (fun _ => rfl)
  fit := E.fit

theorem some_of_ne {ψ : X → Option J} (h : ∀ x, ψ x ≠ none) :
    ∃ χ : X → J, ψ = some ∘ χ := by
  choose u hu using (fun x => Option.ne_none_iff_exists'.mp (h x))
  exact ⟨u,funext fun x => hu x⟩

end UCost.RCost.Mixed

end

/-! Direct physical arithmetic with one and the same instruction in every field.
At the rational index every intermediate height is charged. -/
noncomputable section
set_option autoImplicit false

namespace UCost.RCost.Mixed
open _root_.RCost.Rational

variable {J : Type} {K : J → Type} [∀ j, Field (K j)]
    {X Y : Type} {χ : X → Option J} {E : Env (model K) χ}
    {σ : Y → X} {D : Env (model K) (χ ∘ σ)}
    {v w : (x : X) → (model K).K (χ x)}

def Atom (E : Env (model K) χ) (v : (x : X) → (model K).K (χ x)) :=
  P E (fun x => .fld (v x))

namespace Atom

theorem code (h : Atom E v) : P E (fun x => .fld (v x)) := h
theorem bits (h : Atom E v) : Bits E (fun x => (model K).H (χ x) (v x)) := h.code.bits

theorem zero : Atom E (fun _ => 0) := by
  have b (i : Option J) : (model K).H i 0 ≤ 2 := by
    cases i
    · exact height_zero
    · exact Nat.zero_le _
  exact (P.input _).op .zeroK (fun _ => rfl) ((Bits.const 2).mono fun _ => b _)

theorem one : Atom E (fun _ => 1) := by
  have b (i : Option J) : (model K).H i 1 ≤ 2 := by
    cases i
    · exact height_one
    · exact Nat.zero_le _
  exact (P.input _).op .oneK (fun _ => rfl) ((Bits.const 2).mono fun _ => b _)

theorem neg (h : Atom E v) : Atom E (fun x => -v x) := by
  have b (i : Option J) (a : (model K).K i) : (model K).H i (-a) ≤ (model K).H i a := by
    cases i
    · exact height_neg _
    · exact le_rfl
  exact h.code.op .negK (fun _ => rfl) (h.bits.mono fun _ => b _ _)

theorem inv (h : Atom E v) : Atom E (fun x => (v x)⁻¹) := by
  have b (i : Option J) (a : (model K).K i) : (model K).H i a⁻¹ ≤ (model K).H i a := by
    cases i
    · exact height_inv _
    · exact le_rfl
  exact h.code.op .invK (fun _ => rfl) (h.bits.mono fun _ => b _ _)

theorem add (h : Atom E v) (g : Atom E w) : Atom E (fun x => v x + w x) := by
  have b (i : Option J) (a c : (model K).K i) :
      (model K).H i (a+c) ≤ (model K).H i a + (model K).H i c + 1 := by
    cases i
    · exact height_add ..
    · exact Nat.zero_le _
  exact (h.code.pair g.code).op .addK (fun _ => rfl)
    (((h.bits.add g.bits).add (.const 1)).mono fun _ => b _ _ _)

theorem mul (h : Atom E v) (g : Atom E w) : Atom E (fun x => v x * w x) := by
  have b (i : Option J) (a c : (model K).K i) :
      (model K).H i (a*c) ≤ (model K).H i a + (model K).H i c := by
    cases i
    · exact height_mul ..
    · exact Nat.zero_le _
  exact (h.code.pair g.code).op .mulK (fun _ => rfl)
    ((h.bits.add g.bits).mono fun _ => b _ _ _)

theorem test (h : Atom E v) : B E (fun x => v x = 0) :=
  h.code.test .isZero (fun _ => rfl)

theorem cast {n : X → ℕ} (hn : N E n) :
    Atom E (fun x => (n x : (model K).K (χ x))) := by
  have b (i : Option J) (m : ℕ) : (model K).H i m ≤ m+2 := by
    cases i
    · exact height_grid m
    · exact Nat.zero_le _
  apply P.loop hn (a := fun x i => .fld (i : (model K).K (χ x)))
  · simpa using (zero (E := E)).code
  · intro Y σ D e i hi _ hs
    have v : Atom D (fun y => (i y : (model K).K (χ (σ y)))) := hs
    exact (v.add one).code.congr fun y => by rw [Nat.cast_add,Nat.cast_one]
  · exact ⟨_,hn.small.bits.add (.const 2),
      fun _ i hi => (b _ i).trans (Nat.add_le_add_right hi _)⟩

end Atom
end UCost.RCost.Mixed

end

/-! Reading the tag yields a certified scalar projection on the fast branch.
Every non-scalar tag forces an extension-field index by construction. -/
noncomputable section
set_option autoImplicit false

namespace UCost.RCost.Mixed
open scoped Classical

variable {J : Type} {K : J → Type} [∀ j, Field (K j)]
    {X Y : Type} {χ : X → Option J} {E : Env (model K) χ}
    {σ : Y → X} {D : Env (model K) (χ ∘ σ)}
    {v w : (x : X) → (model K).K (χ x)}
    {a b : (x : X) → (model K).k (χ x)}

structure Live (E : Env (model K) χ) (a : (x : X) → (model K).k (χ x)) : Prop where
  code : P E (fun x => (platform K (χ x)).repr (a x))
  bits : Bits E (fun x => (platform K (χ x)).ht (a x))

theorem Live.comp (h : Live E a) (e : From E σ D) :
    Live D (fun y => a (σ y)) := ⟨h.code.comp e,h.bits.comp e⟩

theorem Live.flag (h : Live E a) :
    B E (fun x => Constant K (χ x) (a x)) := h.code.fst.congr (fun _ => flagged K _ _)

theorem Live.project (h : Live E a) (hc : ∀ x, Constant K (χ x) (a x)) :
    ∃ v : (x : X) → (model K).K (χ x), Atom E v ∧ ∀ x, ground K (χ x) (v x) = a x := by
  choose v hv using hc
  refine ⟨v, h.code.snd.congr ?_, hv⟩
  intro x
  rw [← hv,encoded]
  rfl

theorem Atom.lift (h : Atom E v) :
    P E (fun x => (platform K (χ x)).repr (ground K (χ x) (v x))) :=
  ((P.lit 1).pair h.code).congr fun _ => (encoded ..).symm

theorem not_none (i : Option J) (z : (model K).k i)
    (h : ¬Constant K i z) : i ≠ none := by
  rintro rfl
  exact h (none_constant K z)

theorem not_both (i : Option J) (y z : (model K).k i)
    (h : ¬(Constant K i y ∧ Constant K i z)) : i ≠ none := by
  rintro rfl
  exact h ⟨none_constant K y, none_constant K z⟩

theorem asFunction {μ : X → J} {V : Env (model K) (some ∘ μ)}
    {f : (x : X) → RatFunc (K (μ x))}
    (h : Live V f) : Physical.Data (restricted V) f :=
  discharge h.code h.bits

end UCost.RCost.Mixed

end

/-! Scalar instructions are applied exactly when all inputs have the
constant tag. Integer arithmetic for coefficient addressing is confined
to the extension-field branch. -/
noncomputable section
set_option autoImplicit false

namespace UCost.RCost.Mixed
open scoped Classical

variable {J : Type} {K : J → Type} [∀ j, Field (K j)]
    {X Y : Type} {χ : X → Option J} {E : Env (model K) χ}
    {σ : Y → X} {D : Env (model K) (χ ∘ σ)}
    {v w : (x : X) → (model K).K (χ x)}
    {a b : (x : X) → (model K).k (χ x)}

theorem Live.neg_proper (h : Live E a) (hn : ∀ x, χ x ≠ none) :
    P E (fun x => (platform K (χ x)).repr (-a x)) := by
  obtain ⟨μ,rfl⟩ := some_of_ne hn
  exact charge (asFunction h).neg

theorem Live.neg (h : Live E a) :
    P E (fun x => (platform K (χ x)).repr (-a x)) := by
  apply P.split h.flag
  · intro Y σ D e ht
    obtain ⟨v,hv,he⟩ := (h.comp e).project ht
    exact hv.neg.lift.congr fun y => by rw [map_neg,he]; rfl
  · intro Y σ D e ht
    exact (h.comp e).neg_proper (fun y => not_none _ _ (ht y))

theorem Live.inv_proper (h : Live E a) (hn : ∀ x, χ x ≠ none) :
    P E (fun x => (platform K (χ x)).repr ((a x)⁻¹)) := by
  obtain ⟨μ,rfl⟩ := some_of_ne hn
  exact charge (asFunction h).inv

theorem Live.inv (h : Live E a) :
    P E (fun x => (platform K (χ x)).repr ((a x)⁻¹)) := by
  apply P.split h.flag
  · intro Y σ D e ht
    obtain ⟨v,hv,he⟩ := (h.comp e).project ht
    exact hv.inv.lift.congr fun y => by rw [map_inv₀,he]; rfl
  · intro Y σ D e ht
    exact (h.comp e).inv_proper (fun y => not_none _ _ (ht y))

theorem Live.add_proper (h : Live E a) (g : Live E b) (hn : ∀ x, χ x ≠ none) :
    P E (fun x => (platform K (χ x)).repr (a x + b x)) := by
  obtain ⟨μ,rfl⟩ := some_of_ne hn
  exact charge ((asFunction h).add (asFunction g))

theorem Live.add (h : Live E a) (g : Live E b) :
    P E (fun x => (platform K (χ x)).repr (a x + b x)) := by
  apply P.split (h.flag.and g.flag)
  · intro Y σ D e ht
    obtain ⟨v,hv,he⟩ := (h.comp e).project (fun y => (ht y).1)
    obtain ⟨w,hw,hf⟩ := (g.comp e).project (fun y => (ht y).2)
    exact (hv.add hw).lift.congr fun y => by rw [map_add,he,hf]; rfl
  · intro Y σ D e ht
    exact (h.comp e).add_proper (g.comp e) (fun y => not_both _ _ _ (ht y))

theorem Live.mul_proper (h : Live E a) (g : Live E b) (hn : ∀ x, χ x ≠ none) :
    P E (fun x => (platform K (χ x)).repr (a x * b x)) := by
  obtain ⟨μ,rfl⟩ := some_of_ne hn
  exact charge ((asFunction h).mul (asFunction g))

theorem Live.mul (h : Live E a) (g : Live E b) :
    P E (fun x => (platform K (χ x)).repr (a x * b x)) := by
  apply P.split (h.flag.and g.flag)
  · intro Y σ D e ht
    obtain ⟨v,hv,he⟩ := (h.comp e).project (fun y => (ht y).1)
    obtain ⟨w,hw,hf⟩ := (g.comp e).project (fun y => (ht y).2)
    exact (hv.mul hw).lift.congr fun y => by rw [map_mul,he,hf]; rfl
  · intro Y σ D e ht
    exact (h.comp e).mul_proper (g.comp e) (fun y => not_both _ _ _ (ht y))

theorem Live.test_proper (h : Live E a) (hn : ∀ x, χ x ≠ none) :
    B E (fun x => a x = 0) := by
  obtain ⟨μ,rfl⟩ := some_of_ne hn
  exact (asFunction h).test

theorem Live.test (h : Live E a) : B E (fun x => a x = 0) := by
  apply B.split h.flag
  · intro Y σ D e ht
    obtain ⟨v,hv,he⟩ := (h.comp e).project ht
    apply hv.test.congr
    intro y
    rw [← he y]
    let f := ground K ((χ ∘ σ) y)
    exact ⟨fun z => by rw [z,map_zero],fun z => f.injective (z.trans f.map_zero.symm)⟩
  · intro Y σ D e ht
    exact (h.comp e).test_proper (fun y => not_none _ _ (ht y))

end UCost.RCost.Mixed

end

/-! The grid range is tested by repeated addition, never by reading a
characteristic parameter. Rational inputs always take the direct branch. -/
noncomputable section
set_option autoImplicit false

namespace UCost.RCost.Mixed
open scoped Classical

variable {J : Type} {K : J → Type} [∀ j, Field (K j)]
    {X Y : Type} {χ : X → Option J} {E : Env (model K) χ}
    {σ : Y → X} {D : Env (model K) (χ ∘ σ)}
    {v w : (x : X) → (model K).K (χ x)}
    {a b : (x : X) → (model K).k (χ x)}

theorem none_fresh (K : J → Type) [∀ j, Field (K j)] (n : ℕ) :
    Fresh ((model K).K none) n := by
  intro i
  change ((i.val+1 : ℕ) : ℚ) ≠ 0
  exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i.val)

theorem sample_direct {i : Option J} {n : ℕ} (h : Fresh ((model K).K i) n) :
    sample K i n = ground K i n := by
  cases i with
  | none => rfl
  | some j =>
    change exactNode (K j) n = _
    change Fresh (K j) n at h
    rw [exactNode,if_pos h]
    rfl

variable {n : X → ℕ}

theorem cost_fresh (hn : N E n) :
    B E (fun x => Fresh ((model K).K (χ x)) (n x)) := by
  apply B.all hn
  intro Y σ D e i hi
  exact (Atom.cast (hi.add (.const 1))).test.not

theorem extension_node (hn : N E n) (h : ∀ x, ¬Fresh ((model K).K (χ x)) (n x)) :
    P E (fun x => (platform K (χ x)).repr (sample K (χ x) (n x))) := by
  have hn' : ∀ x, χ x ≠ none := by
    intro x he
    apply h x
    rw [he]
    exact none_fresh K (n x)
  obtain ⟨μ,rfl⟩ := some_of_ne hn'
  have hD : N (restricted E) n := hn
  have v := charge (Physical.Data.polynomial (Physical.Dense.X_pow hD))
  apply v.congr
  intro x
  change _ = tagged (exactNode (K (μ x)) (n x))
  rw [exactNode,if_neg (show ¬Fresh (K (μ x)) (n x) from h x)]
  rfl

theorem grid_cost (hn : N E n) :
    P E (fun x => (platform K (χ x)).repr ((platform K (χ x)).node (n x))) := by
  apply P.split (cost_fresh hn)
  · intro Y σ D e h
    apply (Atom.cast (hn.comp e)).lift.congr
    intro y
    exact congrArg ((platform K _).repr) (sample_direct (K := K) (h y)).symm
  · intro Y σ D e h
    exact extension_node (hn.comp e) h

end UCost.RCost.Mixed

end

/-!
# A single program for both unit costs and measured rational heights

The index identifying the rational input is never part of the program's
data. All scalar and extension operations and grid choices have uniform
implementation witnesses in the same high-level language.
-/
noncomputable section
set_option autoImplicit false

namespace UCost.RCost.Mixed

variable {J : Type} (K : J → Type) [∀ j, Field (K j)]

instance work : Work (model K) where
  field := platform K
  cz {X χ E} := (Atom.zero (E := E)).lift.congr fun _ => by rw [map_zero]
  co {X χ E} := (Atom.one (E := E)).lift.congr fun _ => by rw [map_one]
  cg hn := grid_cost hn
  cn hp hb := (Live.mk hp hb).neg
  ci hp hb := (Live.mk hp hb).inv
  ct hp hb := (Live.mk hp hb).test
  ca hp hb hq hc := (Live.mk hp hb).add (Live.mk hq hc)
  cm hp hb hq hc := (Live.mk hp hb).mul (Live.mk hq hc)

theorem lift : Lift (model K) (ground K) where
  code {_X _χ E a} h := (show Atom E a from h).lift
  height i a := ground_height K i a

end UCost.RCost.Mixed

end
