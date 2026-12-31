import NR53.Vacuum
import NR53.Embed

/-! Oriented products and coordinate volumes. A repeated
coordinate annihilates the highest component in every characteristic. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Wedge
section
open Matrix Finset Module
variable {F V W Z : Type} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W] [AddCommGroup Z] [Module F Z]
open Skew
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

section

def word (F : Type) [Field F] [Module F V] (v : I → V) : List I → Ext F V
  | [] => 1
  | i::l => gen F (v i) * word F v l

omit [Fintype I] [DecidableEq I] in
theorem word_append (v : I → V) (l m : List I) :
    word F v (l ++ m) = word F v l * word F v m := by
  induction l with
  | nil => simp [word]
  | cons i l ih => simp [word,ih,mul_assoc]

omit [Fintype I] [DecidableEq I] in
theorem push_word (f : V →ₗ[F] W) (v : I → V) (l : List I) :
    push f (word F v l) = word F (f ∘ v) l := by
  induction l with
  | nil => simp [word]
  | cons i l ih => rw [word,word,map_mul,push_gen,ih]; rfl

omit [Fintype I] [DecidableEq I] in
theorem word_kill (v : I → V) {i : I} {l : List I} (e : i ∈ l) :
    gen F (v i) * word F v l = 0 := by
  induction l with
  | nil => cases e
  | cons j l ih =>
    rw [word,← mul_assoc]
    rcases List.mem_cons.mp e with rfl|h
    · rw [gen_self,zero_mul]
    · rw [gen_swap,neg_mul,mul_assoc,ih h,mul_zero,_root_.neg_zero]

omit [Fintype I] [DecidableEq I] in
theorem cut_out (v : I → V) (d : Dual F V) (l : List I) (u : ∀ i ∈ l, d (v i) = 0) :
    cut d (word F v l) = 0 := by
  induction l with
  | nil => exact cut_one d
  | cons j l ih =>
    rw [word,cut_gen,u j (by simp),zero_smul,ih (fun i q => u i (by simp [q])),
        mul_zero,sub_zero]

abbrev coord (F : Type) [Field F] (i : I) : Dual F (I → F) := LinearMap.proj i

omit [Fintype I] in
theorem peel {i : I} {l : List I} (u : i ∉ l) :
    cut (coord F i) (word F (axis F) (i::l)) = word F (axis F) l := by
  rw [word,cut_gen,cut_out _ _ _ (fun j q => ?_)]
  · simp [coord,axis]
  · have h : i ≠ j := fun e => u (e.symm ▸ q)
    simp [coord,axis,h]

omit [Fintype I] in
theorem normalized {l : List I} (u : l.Nodup) :
    strip (l.map (coord F)) (word F (axis F) l) = 1 := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [List.nodup_cons] at u
    rw [List.map_cons,strip_cons,peel u.1,ih u.2]

theorem volume {l : List I} (u : l.Nodup) (h : ∀ i, i ∈ l) :
    Volume (word F (axis F) l) := by
  refine ⟨?_,_,normalized u⟩
  intro x
  have e : x = ∑ i, x i • axis F i := by
    ext i; exact (embed_at (f := id) Function.injective_id x i).symm
  rw [e,map_sum,Finset.sum_mul]
  exact sum_eq_zero fun i _ => by rw [map_smul,smul_mul_assoc,word_kill _ (h i),smul_zero]

end

/-! Scalar pairing criterion applied to an arbitrary family of
vectors, including dependent vectors and the empty family. -/
section

omit [DecidableEq I] in
def extend (v : I → V) : (I → F) →ₗ[F] V where
  toFun := fun x => ∑ i, x i • v i
  map_add' := by intros; simp [add_smul,Finset.sum_add_distrib]
  map_smul' := by intros; simp [Finset.smul_sum,mul_smul]

@[simp] theorem extend_axis (v : I → V) (i : I) : extend v (axis F i) = v i := by
  change ∑ j, (axis F i) j • v j = v i
  rw [sum_eq_single i]
  · simp [axis]
  · intro j _ h; simp [axis,h]
  · simp

namespace Form
variable (A : Form F V) (v : I → V)

def table : Matrix I I F := Matrix.of fun i j => A.val (v i) (v j)

omit [DecidableEq I] in
theorem row (x y : I → F) :
    (A.pull (extend v)).val x y = x ⬝ᵥ A.table v *ᵥ y := by
  change A.val (∑ i, x i • v i) (∑ j, y j • v j) = _
  rw [map_sum A.val,LinearMap.sum_apply]
  simp only [map_sum,map_smul,LinearMap.smul_apply,smul_eq_mul,
    mulVec,dotProduct,table,of_apply]
  apply sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro j _; ring

omit [DecidableEq I] in
theorem table_alt : Alt (A.table v) := fun x => by rw [← A.row]; exact (A.pull _).alt x

theorem paired {l : List I} (u : l.Nodup) (h : ∀ i, i ∈ l) :
    vac (A.C (word F v l)) ≠ 0 ↔ Regular (A.table v) := by
  have w : word F v l = push (extend v) (word F (axis F) l) := by
    rw [push_word,show (extend v) ∘ axis F = v from funext (extend_axis v)]
  rw [w,A.natural,vac_push]
  have m := volume (F := F) u h
  have r (x y : I → F) : (A.pull (extend v)).val x y = -(A.table v *ᵥ x) ⬝ᵥ y := by
    rw [A.row,A.table_alt v |>.skew,dotProduct_comm y,neg_dotProduct]
  constructor
  · intro e x z
    have q : (A.pull (extend v)).val x = 0 := by
      apply LinearMap.ext; intro y; rw [r,z,_root_.neg_zero,zero_dotProduct]; rfl
    exact funext fun i => m.left _ e x q (coord F i)
  · intro g
    apply m.right
    intro d
    obtain ⟨z,rfl⟩ := (dotProductEquiv F I).surjective d
    obtain ⟨x,g⟩ := g.surj (-z)
    refine ⟨x,?_⟩
    apply LinearMap.ext; intro y; rw [r,g,neg_neg]; rfl

end Form

end

/-! Adjoin one test coordinate. Its contraction rule determines
the sign of all subsequent two-coordinate tests. -/
section

def extra (d : Dual F V) (q : F) : Dual F (F × V) where
  toFun x := q * x.1 + d x.2
  map_add' := by intros; simp; ring
  map_smul' := by intros; simp; ring

abbrev tailIn (F V : Type) [Field F] [AddCommGroup V] [Module F V] :=
  LinearMap.inr F F V

def addAxis (F : Type) [Field F] [Module F V] (v : I → V) : Option I → F × V
  | none => (1,0)
  | some i => (0,v i)

def headList (l : List I) : List (Option I) := none :: l.map some

omit [Fintype I] [DecidableEq I] in
theorem head_nodup {l : List I} (a : l.Nodup) : (headList l).Nodup := by
  exact List.nodup_cons.mpr ⟨by simp,a.map (fun _ _ e => Option.some.inj e)⟩

omit [Fintype I] [DecidableEq I] in
theorem head_all {l : List I} (a : ∀ i, i ∈ l) : ∀ i, i ∈ headList l := by
  rintro (_|i) <;> simp [headList,a]

omit [Fintype I] [DecidableEq I] in
theorem add_word (v : I → V) (l : List I) :
    word F (addAxis F v) (headList l) =
      gen F (1,0) * push (tailIn F V) (word F v l) := by
  rw [headList,word,push_word]
  congr 1
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.map_cons,word,word,ih]; rfl

namespace Form
variable (A : Form F V) (d : Dual F V)

def adjoin : Form F (F × V) where
  val :=
    { toFun := fun x => extra (x.1 • d + A.val x.2) (-(d x.2))
      map_add' := by
        intro x y; apply LinearMap.ext; intro z
        simp [extra,add_smul]; ring
      map_smul' := by
        intro a x; apply LinearMap.ext; intro z
        simp [extra,mul_smul]; ring }
  alt := by intro x; simp [extra,A.alt]; ring

omit [Fintype I] [DecidableEq I] in
theorem adjoin_table (v : I → V) :
    (A.adjoin d).table (addAxis F v) = border (A.table v) (d ∘ v) := by
  ext (_|i) (_|j) <;> simp [table,adjoin,extra,border,addAxis]

theorem val_inj {X Y : Form F V} (h : X.val = Y.val) : X = Y := by
  cases X; cases Y; congr

theorem adjoin_pull : (A.adjoin d).pull (tailIn F V) = A := by
  have e : ((A.adjoin d).pull (tailIn F V)).val = A.val := by
    apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
    simp [pull,adjoin,extra,tailIn]
  exact val_inj e

theorem adjoin_head : ((A.adjoin d).val (1,0)).comp (tailIn F V) = d := by
  apply LinearMap.ext; intro x; simp [tailIn,adjoin,extra]

omit [Fintype I] [DecidableEq I] in
theorem adjoin_C (v : I → V) (l : List I) :
    (A.adjoin d).C (word F (addAxis F v) (headList l)) =
      gen F (1,0) * push (tailIn F V) (A.C (word F v l)) +
      push (tailIn F V) (cut d (A.C (word F v l))) := by
  rw [add_word,expand,natural,adjoin_pull,cut_push,adjoin_head]

end Form

end

/-! P.3. The coefficient extracted by the two exterior arguments
agrees with the two-border test, including a direct scalar entry. -/
section

def sample (d z : Dual F V) (q : F) (a : Ext F V) :=
  q * vac a + vac (cut z (cut d a))

omit [Fintype I] [DecidableEq I] in
theorem extra_axis (d : Dual F V) (q : F) (v : I → V) :
    extra d q ∘ addAxis F v = Skew.cons q (d ∘ v) := by
  funext i; cases i <;> simp [extra,addAxis,Skew.cons]

@[simp] theorem extra_comp (d : Dual F V) (q : F) : (extra d q).comp (tailIn F V) = d := by
  apply LinearMap.ext; intro x; simp [extra,tailIn]

namespace Form
variable (A : Form F V) (v : I → V) (d z : Dual F V) (q : F)

omit [Fintype I] [DecidableEq I] in
theorem twice (l : List I) :
    vac (((A.adjoin d).adjoin (extra z q)).C
      (word F (addAxis F (addAxis F v)) (headList (headList l)))) =
      sample d z q (A.C (word F v l)) := by
  rw [adjoin_C,map_add,map_mul,vac_gen,zero_mul,zero_add,vac_push,
    adjoin_C,map_add,cut_gen,cut_push,cut_push,extra_comp]
  simp [extra,sample,vac_push]

theorem test {l : List I} (u : l.Nodup) (h : ∀ i, i ∈ l) :
    sample d z q (A.C (word F v l)) ≠ 0 ↔ Test (A.table v) (d ∘ v) (z ∘ v) q := by
  rw [← A.twice,paired _ _ (head_nodup (head_nodup u)) (head_all (head_all h)),
      adjoin_table,adjoin_table,extra_axis]
  rfl

end Form

end

end

/-! A filtered exterior expression. Both components are derived
together. The second keeps the terms of maximum allowed price,
and both have the prescribed row minus column count. -/
section
open Matrix Finset Module Skew
variable {F I J : Type} [Field F] [DecidableEq I] [DecidableEq J]
  {p s : I → ℤ} {w b u d : ℤ} {x y z t : Ext F (I → F)}

section

abbrev basisElt (F : Type) [Field F] (i : I) := gen F (axis F i)

inductive Exposure (p s : I → ℤ) :
    ℤ → ℤ → Ext F (I → F) → Ext F (I → F) → Prop
  | nil : Exposure p s 0 0 1 1
  | zero {w b : ℤ} : Exposure p s w b 0 0
  | add {w b : ℤ} {x y z t : Ext F (I → F)} : Exposure p s w b x y → Exposure p s w b z t →
      Exposure p s w b (x+z) (y+t)
  | scale {w b : ℤ} {x y : Ext F (I → F)} (c : F) : Exposure p s w b x y → Exposure p s w b (c • x) (c • y)
  | up {w b u : ℤ} {x y : Ext F (I → F)} : Exposure p s w b x y → w < u → Exposure p s u b x 0
  | left {w b : ℤ} {x y : Ext F (I → F)} (i : I) : Exposure p s w b x y →
      Exposure p s (p i + w) (s i + b) (basisElt F i * x) (basisElt F i * y)

namespace Exposure

theorem sub (c : Exposure p s w b x y) (a : Exposure p s w b z t) :
    Exposure p s w b (x-z) (y-t) := by
  simpa [sub_eq_add_neg] using c.add (a.scale (-1))

theorem change (c : Exposure p s w b x y) (a : w = u) (e : b = d) :
    Exposure p s u d x y := a ▸ e ▸ c

theorem product (c : Exposure p s w b x y) (a : Exposure p s u d z t) :
    Exposure p s (w+u) (b+d) (x*z) (y*t) := by
  induction c with
  | nil => simpa using a
  | zero => rw [zero_mul,zero_mul]; exact .zero
  | add _ _ h g => rw [add_mul,add_mul]; exact h.add g
  | scale r _ h => rw [smul_mul_assoc,smul_mul_assoc]; exact h.scale r
  | up _ m h => rw [zero_mul]; exact h.up (by omega)
  | left i _ h =>
    rw [mul_assoc,mul_assoc]
    exact (h.left i).change (by omega) (by omega)

theorem atom (p s : I → ℤ) (i : I) :
    Exposure p s (p i) (s i) (basisElt F i) (basisElt F i) := by
  simpa using (Exposure.nil (p := p) (s := s) (F := F)).left i

theorem sum {K : Type} (a : Finset K) (f g : K → Ext F (I → F))
    (m : ∀ i ∈ a, Exposure p s w b (f i) (g i)) :
    Exposure p s w b (∑ i ∈ a, f i) (∑ i ∈ a, g i) := by
  classical
  induction a using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty]; exact .zero
  | insert i a e h =>
    rw [sum_insert e,sum_insert e]
    exact (m i (by simp)).add (h (fun j u => m j (by simp [u])))

theorem transport {q r : J → ℤ} (c : Exposure p s w b x y)
    {f g : (I → F) →ₗ[F] (J → F)}
    (e : ∀ i, Exposure q r (p i) (s i) (gen F (f (axis F i))) (gen F (g (axis F i)))) :
    Exposure q r w b (push f x) (push g y) := by
  induction c with
  | nil => rw [map_one,map_one]; exact .nil
  | zero => rw [map_zero,map_zero]; exact .zero
  | add _ _ h g => rw [map_add,map_add]; exact h.add g
  | scale r _ h => rw [map_smul,map_smul]; exact h.scale r
  | up _ m h => rw [map_zero]; exact h.up m
  | left i _ h =>
    rw [map_mul,map_mul,basisElt,push_gen,push_gen]
    exact (e i).product h

end Exposure

end

/-! All pairings have nonnegative slack. An expression of exact
price can use only zero-slack contacts, after summing each child. -/
section

structure Priced (p s : I → ℤ) (u d : ℤ) (f g : Dual F (I → F)) : Prop where
  lower : ∀ i, f (axis F i) ≠ 0 → 0 ≤ u + p i ∧ d + s i = 0
  tight : ∀ i, g (axis F i) = if u + p i = 0 then f (axis F i) else 0

def Compatible (p s : I → ℤ) (A B : Form F (I → F)) :=
  ∀ i, Priced p s (p i) (s i) (A.val (axis F i)) (B.val (axis F i))

namespace Exposure
variable {f g : Dual F (I → F)} {A B : Form F (I → F)}

theorem pair_atom (c : Exposure p s w b x y) (a : Priced p s u d f g) (i : I) :
    Exposure p s (u+(p i+w)) (d+(s i+b)) (f (axis F i) • x) (g (axis F i) • y) := by
  rw [a.tight]
  by_cases h : f (axis F i) = 0
  · simp only [h,ite_self,zero_smul]; exact .zero
  obtain ⟨l,e⟩ := a.lower _ h
  split
  · exact (c.scale _).change (by omega) (by omega)
  · rw [zero_smul]
    exact ((c.scale _).up (show w < u+(p i+w) by omega)).change rfl (by omega)

theorem cut_pair (c : Exposure p s w b x y) (a : Priced p s u d f g) :
    Exposure p s (u+w) (d+b) (cut f x) (cut g y) := by
  induction c with
  | nil => rw [cut_one,cut_one]; exact .zero
  | zero => rw [map_zero,map_zero]; exact .zero
  | add _ _ h k => rw [map_add,map_add]; exact h.add k
  | scale r _ h => rw [map_smul,map_smul]; exact h.scale r
  | up _ m h => rw [map_zero]; exact h.up (by omega)
  | left i v h =>
    rw [basisElt,cut_gen,cut_gen]
    exact (v.pair_atom a i).sub ((h.left i).change (by omega) (by omega))

theorem contract (c : Exposure p s w b x y) (a : Compatible p s A B) :
    Exposure p s w b (A.C x) (B.C y) := by
  induction c with
  | nil => rw [A.one,B.one]; exact .nil
  | zero => rw [map_zero,map_zero]; exact .zero
  | add _ _ h k => rw [map_add,map_add]; exact h.add k
  | scale r _ h => rw [map_smul,map_smul]; exact h.scale r
  | up _ m h => rw [map_zero]; exact h.up m
  | left i _ h =>
    rw [basisElt,A.expand,B.expand]
    exact (h.left i).add (h.cut_pair (a i))

theorem scalar (c : Exposure p s w b x y) :
    (vac x ≠ 0 → 0 ≤ w ∧ b = 0) ∧ vac y = if w = 0 then vac x else 0 := by
  induction c with
  | nil => simp
  | zero => simp
  | @add w b x y z t _ _ h k =>
    rw [map_add,map_add,h.2,k.2,ite_add_ite,zero_add]
    refine ⟨fun e => ?_,rfl⟩
    by_cases v : vac x = 0
    · exact k.1 (fun q => e (by rw [v,q,zero_add]))
    · exact h.1 v
  | scale r _ h =>
    simp only [map_smul,smul_eq_mul,h.2,mul_ite,mul_zero]
    exact ⟨fun e => h.1 (right_ne_zero_of_mul e),trivial⟩
  | up _ m h =>
    rw [map_zero]
    constructor
    · intro g; obtain ⟨v,l⟩ := h.1 g; exact ⟨by omega,l⟩
    split
    · by_contra q; have := h.1 (Ne.symm q); omega
    · rfl
  | left => simp [basisElt]

end Exposure

end

/-! Equivalent description as a span of distinct-axis products.
No enumeration of this span takes place in the algorithm. -/
section

def weight (p : I → ℤ) (l : List I) := (l.map p).sum

omit [DecidableEq I] in
@[simp] theorem weight_nil (p : I → ℤ) : weight p [] = 0 := rfl
omit [DecidableEq I] in
@[simp] theorem weight_cons (p : I → ℤ) (i : I) (l : List I) :
    weight p (i::l) = p i + weight p l := by simp [weight]

abbrev term (F : Type) [Field F] (l : List I) := word F (axis F) l

inductive Polys (p s : I → ℤ) (w b : ℤ) :
    Ext F (I → F) → Ext F (I → F) → Prop
  | zero : Polys p s w b 0 0
  | add {x y z t : Ext F (I → F)} : Polys p s w b x y → Polys p s w b z t →
      Polys p s w b (x+z) (y+t)
  | scale {x y : Ext F (I → F)} (c : F) : Polys p s w b x y → Polys p s w b (c • x) (c • y)
  | leaf (l : List I) : l.Nodup → weight p l ≤ w → weight s l = b →
      Polys p s w b (term F l) (if weight p l = w then term F l else 0)

theorem Polys.up (c : Polys p s w b x y) (a : w < u) : Polys p s u b x 0 := by
  induction c with
  | zero => exact .zero
  | add _ _ h k => simpa using h.add k
  | scale r _ h => simpa using h.scale r
  | leaf l n q e =>
    have m := Polys.leaf (F := F) l n (q.trans a.le) e
    rwa [ite_eq_right (q.trans_lt a).ne] at m

theorem Polys.left (c : Polys p s w b x y) (i : I) :
    Polys p s (p i + w) (s i + b) (basisElt F i * x) (basisElt F i * y) := by
  induction c with
  | zero => rw [mul_zero]; exact .zero
  | add _ _ h k => rw [mul_add,mul_add]; exact h.add k
  | scale r _ h => rw [mul_smul_comm,mul_smul_comm]; exact h.scale r
  | leaf l n q e =>
    by_cases a : i ∈ l
    · rw [mul_ite,mul_zero,basisElt,term,word_kill _ a,ite_self]; exact .zero
    · have m := Polys.leaf (F := F) (p := p) (s := s) (w := p i+w) (b := s i+b)
        (i::l) (List.nodup_cons.mpr ⟨a,n⟩) (by simp [q]) (by simp [e])
      simp only [weight_cons,add_right_inj] at m
      rw [mul_ite,mul_zero]
      exact m

theorem Exposure.polys (c : Exposure p s w b x y) : Polys p s w b x y := by
  induction c with
  | nil => exact Polys.leaf [] List.nodup_nil le_rfl rfl
  | zero => exact .zero
  | add _ _ h k => exact h.add k
  | scale r _ h => exact h.scale r
  | up _ e h => exact h.up e
  | left i _ h => exact h.left i

theorem Exposure.of_term (p s : I → ℤ) (l : List I) :
    Exposure p s (weight p l) (weight s l) (term F l) (term F l) := by
  induction l with
  | nil => exact .nil
  | cons i l ih => rw [weight_cons,weight_cons]; exact ih.left i

end

/-! The vector obtained by reading a prescribed first argument
in the component of degree two. -/
section

omit [DecidableEq I] in
def firstVec : Ext F (I → F) →ₗ[F] (I → F) where
  toFun a i := vac (cut (coord F i) a)
  map_add' := fun _ _ => by ext; simp
  map_smul' := fun _ _ => by ext; simp

omit [DecidableEq I] in
def response (f : Dual F (I → F)) : Ext F (I → F) →ₗ[F] (I → F) :=
  firstVec.comp (cut f)

def focus (j : I) : Ext F (I → F) →ₗ[F] Ext F (I → F) where
  toFun a := vac a • 1 + basisElt F j * gen F (response (coord F j) a)
  map_add' := by intros; simp [add_smul,mul_add]; abel
  map_smul' := by intros; simp [smul_add,mul_smul]

omit [DecidableEq I] in
@[simp] theorem first_gen (v : I → F) (a : Ext F (I → F)) :
    firstVec (gen F v * a) = vac a • v := by
  ext i
  change vac (cut (coord F i) _) = _
  rw [cut_gen,map_sub,map_mul,vac_gen,zero_mul,sub_zero,map_smul,smul_eq_mul,
      Pi.smul_apply,smul_eq_mul,mul_comm]; rfl

omit [DecidableEq I] in
@[simp] theorem first_atom (v : I → F) : firstVec (gen F v) = v := by
  simpa using first_gen v 1

omit [DecidableEq I] in
theorem response_gen (f : Dual F (I → F)) (v : I → F) (a : Ext F (I → F)) :
    response f (gen F v * a) = f v • firstVec a - vac (cut f a) • v := by
  rw [response,LinearMap.comp_apply,cut_gen,map_sub,map_smul,first_gen]

omit [DecidableEq I] in
theorem response_pair (f : Dual F (I → F)) (v u : I → F) :
    response f (gen F v * gen F u) = f v • u - f u • v := by
  rw [response_gen,first_atom,CliffordAlgebra.contractLeft_ι,AlgHom.commutes]
  rfl

theorem focus_def (j : I) :
    focus j x = vac x • 1 + basisElt F j * gen F (response (coord F j) x) := rfl

theorem focus_empty (j : I) : focus j (1 : Ext F (I → F)) = 1 := by
  simp [focus_def,response]

theorem focus_pair (j i k : I) :
    focus j (term F [i,k]) = if j = i ∨ j = k then term F [i,k] else 0 := by
  simp only [focus_def,term,word,mul_one,response_pair,map_mul,vac_gen,zero_mul,zero_smul,
    zero_add,basisElt]
  by_cases g : j = i
  · subst i
    by_cases h : j = k
    · subst k; simp
    · simp [axis,coord,h]
  by_cases h : j = k
  · subst k
    rw [ite_eq_left (Or.inr rfl),gen_swap (axis F i)]
    simp [coord,axis,g]
  · simp [coord,axis,g,h]

theorem focus_long (j i k r : I) (l : List I) : focus j (term F (i::k::r::l)) = 0 := by
  simp only [focus_def,term,word,response_gen,first_gen,cut_gen,map_sub,map_mul,
    map_smul,vac_gen,zero_mul,smul_zero,zero_smul,sub_zero,zero_add,map_zero,mul_zero]

end

end

end NR53.Wedge
