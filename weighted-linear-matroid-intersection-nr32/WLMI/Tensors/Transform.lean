import WLMI.Tensors.ProductInterface
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! # Linear maps, with a bound on the sum of layer sizes

A layer charges its input and output dimensions and the cost of every
nonzero coefficient. Composition adds the bills. The compiler below
derives both directions of the linear map from this description.
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Weave
open Function Finset Model Model.Build WLMI.Flag
variable {K X Y Z W : Type} [Field K] [DecidableEq K] {l m n h t u v d : ℕ}
open Matrix
open scoped Kronecker
variable [Fintype X] [Fintype Y] [Fintype Z] [Fintype W]
  {A : Matrix X Y (R K l)} {B : Matrix Y Z (R K l)}

abbrev count (X : Type) [Fintype X] := Fintype.card X

def Fee (x : R K l) (t : ℕ) := x = 0 ∨ 2 ≤ t ∧ Ready x t

inductive Wire {K : Type} [Field K] [DecidableEq K] {l : ℕ} :
    {X Y : Type} → [Fintype X] → [Fintype Y] → Matrix X Y (R K l) → ℕ → Prop
  | flat {X Y : Type} [Fintype X] [Fintype Y] {A : Matrix X Y (R K l)}
      (c : X → Y → ℕ) (ok : ∀ i j, Fee (A i j) (c i j)) :
      Wire A (1+count X+count Y+∑ i, ∑ j, c i j)
  | step {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
      {A : Matrix X Y (R K l)} {B : Matrix Y Z (R K l)} {t u : ℕ}
      (left : Wire A t) (right : Wire B u) : Wire (A*B) (t+u)
  | mono {X Y : Type} [Fintype X] [Fintype Y] {A : Matrix X Y (R K l)}
      {t u : ℕ} (small : Wire A t) (h : t ≤ u) : Wire A u

theorem Wire.dims (p : Wire A t) : 1+count X+count Y ≤ t := by
  induction p with
  | flat => omega
  | step _ _ h k => omega
  | mono _ h ih => omega

theorem Wire.full (h : ∀ i j, Ready (A i j) t) :
    Wire A (1+count X+count Y+count X*count Y*(t+2)) := by
  refine (Wire.flat (fun _ _ => t+2) (A:=A)
    (fun i j => .inr ⟨by omega,(h i j).mono (by omega)⟩)).mono ?_
  simp [count,mul_assoc]

theorem Wire.scaleR (p : Wire A t) (W : Type) [Fintype W] [DecidableEq W]
    (hw : 1 ≤ count W) :
    Wire (A ⊗ₖ (1:Matrix W W (R K l))) (t*count W) := by
  induction p with
  | flat c h =>
    refine (Wire.flat (fun i j => if i.2=j.2 then c i.1 j.1 else 0) ?_).mono ?_
    · rintro ⟨i,u⟩ ⟨j,v⟩
      by_cases e : u = v
      · simpa [kronecker_apply,one_apply,e] using (h i j)
      · exact .inl (by simp [one_apply,e])
    · simp [Fintype.sum_prod_type,count]
      unfold count at hw
      simp only [← Finset.mul_sum]
      ring_nf; omega
  | step _ _ p q =>
    rw [add_mul,← Matrix.one_mul (1 : Matrix W W (R K l)),Matrix.mul_kronecker_mul]
    exact p.step q
  | mono _ h ih => exact ih.mono (Nat.mul_le_mul_right _ h)

theorem Wire.scaleL (p : Wire A t) (W : Type) [Fintype W] [DecidableEq W]
    (hw : 1 ≤ count W) :
    Wire ((1:Matrix W W (R K l)) ⊗ₖ A) (t*count W) := by
  induction p with
  | flat c h =>
    refine (Wire.flat (fun i j => if i.1=j.1 then c i.2 j.2 else 0) ?_).mono ?_
    · rintro ⟨u,i⟩ ⟨v,j⟩
      by_cases e : u = v
      · simpa [kronecker_apply,one_apply,e] using (h i j)
      · exact .inl (by simp [one_apply,e])
    · simp [Fintype.sum_prod_type,count]
      unfold count at hw
      ring_nf; omega
  | step _ _ p q =>
    rw [add_mul,← Matrix.one_mul (1 : Matrix W W (R K l)),Matrix.mul_kronecker_mul]
    exact p.step q
  | mono _ h ih => exact ih.mono (Nat.mul_le_mul_right _ h)

theorem Wire.kr {C : Matrix Z W (R K l)} (p : Wire A t) (q : Wire C u)
    (hx : 1 ≤ count X) (hw : 1 ≤ count W) :
    Wire (A ⊗ₖ C) (u*count X + t*count W) := by
  classical
  simpa only [← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one] using
    (q.scaleL X hx).step (p.scaleR W hw)

theorem Wire.rename (p : Wire A t) {M N : Type} [Fintype M] [Fintype N]
    (e : M ≃ X) (f : N ≃ Y) : Wire (A.submatrix e f) t := by
  induction p generalizing M N with
  | flat c h =>
    refine (Wire.flat (fun i j => c (e i) (f j)) (fun i j => h _ _)).mono ?_
    simp only [count,Fintype.card_congr e,Fintype.card_congr f,Equiv.sum_comp f]
    rw [Equiv.sum_comp e (fun i => ∑ j, c i j)]
  | step _ _ p q =>
    rw [← Matrix.submatrix_mul_equiv _ _ _ (Equiv.refl _) _]
    exact (p e _).step (q _ f)
  | mono _ h ih => exact (ih _ _).mono h

end WLMI.Weave
end

/-! # Finite trilinear forms and renaming their three coordinate sets -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Weave
open Function Finset Model Model.Build WLMI.Flag
variable {K X Y Z W : Type} [Field K] [DecidableEq K] {l m n h t u v d : ℕ}
variable {F : Type*} [CommRing F]

structure Tri (F : Type*) where
  X : Type
  Y : Type
  Z : Type
  [fx : Fintype X]
  [fy : Fintype Y]
  [fz : Fintype Z]
  [nx : Nonempty X]
  [ny : Nonempty Y]
  [nz : Nonempty Z]
  val : X → Y → Z → F

attribute [instance] Tri.fx Tri.fy Tri.fz Tri.nx Tri.ny Tri.nz

abbrev tri {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] [Nonempty X]
    [Nonempty Y] [Nonempty Z] (a : X → Y → Z → F) : Tri F := ⟨X,Y,Z,a⟩

namespace Tri

variable {P Q S T : Tri F}

abbrev size (P : Tri F) := count P.X

theorem size_pos (P : Tri F) : 1 ≤ P.size := Fintype.card_pos

def Iso (P Q : Tri F) : Prop :=
  ∃ (a : P.X ≃ Q.X) (b : P.Y ≃ Q.Y) (c : P.Z ≃ Q.Z),
    ∀ i j k, P.val i j k = Q.val (a i) (b j) (c k)

theorem Iso.refl (P : Tri F) : Iso P P :=
  ⟨Equiv.refl _,Equiv.refl _,Equiv.refl _,fun _ _ _ => rfl⟩

theorem Iso.symm (h : Iso P Q) : Iso Q P := by
  obtain ⟨a,b,c,hh⟩ := h
  exact ⟨a.symm,b.symm,c.symm,fun i j k => by simp [hh]⟩

theorem Iso.trans (h : Iso P Q) (g : Iso Q S) : Iso P S := by
  obtain ⟨a,b,c,hh⟩ := h
  obtain ⟨d,e,f,gg⟩ := g
  exact ⟨a.trans d,b.trans e,c.trans f,fun i j k => (hh ..).trans (gg ..)⟩

instance equiv (F : Type*) [CommRing F] : Setoid (Tri F) := ⟨Iso,⟨Iso.refl,Iso.symm,Iso.trans⟩⟩

theorem Iso.size (h : Iso P Q) : P.size = Q.size := by
  obtain ⟨a,_⟩ := h; exact Fintype.card_congr a

abbrev box (P Q : Tri F) : Tri F :=
  tri fun (i : P.X × Q.X) (j : P.Y × Q.Y) (k : P.Z × Q.Z) =>
    P.val i.1 j.1 k.1 * Q.val i.2 j.2 k.2

abbrev flip (P : Tri F) : Tri F := tri fun i j k => P.val i k j

abbrev unit (F : Type*) [CommRing F] : Tri F := tri fun (_ _ _ : Unit) => (1:F)

theorem Iso.box (h : Iso P S) (g : Iso Q T) : Iso (P.box Q) (S.box T) := by
  obtain ⟨a,b,c,h⟩ := h
  obtain ⟨d,e,f,g⟩ := g
  exact ⟨a.prodCongr d,b.prodCongr e,c.prodCongr f,fun i j k =>
    congrArg₂ (·*·) (h ..) (g ..)⟩

theorem Iso.flip (h : Iso P S) : Iso P.flip S.flip := by
  obtain ⟨a,b,c,h⟩ := h; exact ⟨a,c,b,fun i j k => h i k j⟩

theorem box_size (P Q : Tri F) : (P.box Q).size = P.size*Q.size :=
  Fintype.card_prod _ _

theorem box_comm (P Q : Tri F) : Iso (P.box Q) (Q.box P) :=
  ⟨Equiv.prodComm _ _,Equiv.prodComm _ _,Equiv.prodComm _ _,fun _ _ _ => mul_comm _ _⟩

theorem box_assoc (P Q S : Tri F) : Iso ((P.box Q).box S) (P.box (Q.box S)) :=
  ⟨Equiv.prodAssoc _ _ _,Equiv.prodAssoc _ _ _,Equiv.prodAssoc _ _ _,fun _ _ _ => mul_assoc ..⟩

theorem box_unit (P : Tri F) : Iso (P.box (unit F)) P :=
  ⟨Equiv.prodUnique P.X Unit,Equiv.prodUnique P.Y Unit,Equiv.prodUnique P.Z Unit,
    fun _ _ _ => mul_one _⟩

end Tri

def Shape (F : Type*) [CommRing F] := Quotient (Tri.equiv F)

def shape (P : Tri F) : Shape F := Quotient.mk _ P

theorem congr_shape {P Q : Tri F} (h : P.Iso Q) : shape P = shape Q :=
  Quotient.sound h

namespace Shape

instance : One (Shape F) := ⟨shape (Tri.unit F)⟩
instance : Mul (Shape F) :=
  ⟨fun P Q => Quotient.liftOn₂ P Q (fun p q => shape (p.box q))
    fun _ _ _ _ h g => congr_shape (Tri.Iso.box h g)⟩

instance : CommMonoid (Shape F) where
  mul_assoc P Q S := Quotient.inductionOn₃ P Q S fun p q s => congr_shape (Tri.box_assoc p q s)
  one_mul P := Quotient.inductionOn P fun p =>
    congr_shape ((Tri.box_comm _ p).trans (p.box_unit))
  mul_one P := Quotient.inductionOn P fun p => congr_shape p.box_unit
  mul_comm P Q := Quotient.inductionOn₂ P Q fun p q => congr_shape (Tri.box_comm p q)

def flip (P : Shape F) : Shape F :=
  Quotient.liftOn P (fun p => shape p.flip) fun _ _ h => congr_shape (Tri.Iso.flip h)

def size (P : Shape F) : ℕ := Quotient.liftOn P Tri.size fun _ _ h => Tri.Iso.size h

@[simp] theorem size_one : size (1:Shape F) = 1 := Fintype.card_unit
@[simp] theorem size_mul (P Q : Shape F) : size (P*Q) = size P*size Q :=
  Quotient.inductionOn₂ P Q Tri.box_size

@[simp] theorem size_pow (P : Shape F) (n : ℕ) : size (P^n) = size P ^ n := by
  induction n <;> simp [pow_succ, *]

@[simp] theorem flip_mul (P Q : Shape F) : flip (P*Q) = flip P * flip Q :=
  Quotient.inductionOn₂ P Q fun _ _ => rfl

@[simp] theorem flip_flip (P : Shape F) : flip (flip P) = P :=
  Quotient.inductionOn P fun _ => rfl

@[simp] theorem flip_pow (P : Shape F) (n : ℕ) : flip (P^n) = flip P ^ n := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; rfl
  | succ n ih => rw [pow_succ,flip_mul,ih,← pow_succ]

end Shape
end WLMI.Weave
end

/-! # Substitutions on the three legs of a trilinear form -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Weave
open Function Finset Model Model.Build WLMI.Flag
variable {K X Y Z W : Type} [Field K] [DecidableEq K] {l m n h t u v d : ℕ}
variable {F : Type*} [CommRing F]
open Matrix
open scoped Kronecker
namespace Tri
variable {P Q S T : Tri F}

abbrev Idx (P : Tri F) := P.X × P.Y × P.Z

def triple (P : Tri F) (s : Idx P) := P.val s.1 s.2.1 s.2.2

def eval (P : Tri F) (x : P.X → F) (y : P.Y → F) (z : P.Z → F) :=
  ∑ i, ∑ j, ∑ k, P.val i j k * x i * y j * z k

def Maps (P Q : Tri F) (a : Matrix P.X Q.X F) (b : Matrix P.Y Q.Y F)
    (c : Matrix P.Z Q.Z F) :=
  ∀ i j k, Q.val i j k = eval P (fun u => a u i) (fun v => b v j) (fun w => c w k)

theorem eval_prod (P : Tri F) (x : P.X → F) (y : P.Y → F) (z : P.Z → F) :
    eval P x y z = ∑ i : P.Idx, P.triple i * (x i.1 * (y i.2.1 * z i.2.2)) := by
  simp only [eval,triple,Idx,Fintype.sum_prod_type,mul_assoc]

theorem Maps.flat {a : Matrix P.X Q.X F} {b : Matrix P.Y Q.Y F} {c : Matrix P.Z Q.Z F} :
    Maps P Q a b c ↔ Q.triple = P.triple ᵥ* (a ⊗ₖ (b ⊗ₖ c)) := by
  simp only [Maps,eval_prod,funext_iff,vecMul,dotProduct,triple]
  constructor
  · intro h i; exact h i.1 i.2.1 i.2.2
  · intro h i j k; exact h (i,j,k)

theorem Maps.chain {a : Matrix P.X Q.X F} {b : Matrix P.Y Q.Y F} {c : Matrix P.Z Q.Z F}
    {a' : Matrix Q.X S.X F} {b' : Matrix Q.Y S.Y F} {c' : Matrix Q.Z S.Z F}
    (f : Maps P Q a b c) (g : Maps Q S a' b' c') :
    Maps P S (a*a') (b*b') (c*c') := by
  rw [Maps.flat] at *
  rw [g,f,vecMul_vecMul,mul_kronecker_mul,mul_kronecker_mul]

theorem Maps.flip {a : Matrix P.X Q.X F} {b : Matrix P.Y Q.Y F} {c : Matrix P.Z Q.Z F}
    (f : Maps P Q a b c) : Maps P.flip Q.flip a c b := by
  intro i j k
  apply (f i k j).trans
  unfold eval
  refine sum_congr rfl (fun u _ => ?_)
  rw [sum_comm]
  exact sum_congr rfl fun v _ => sum_congr rfl fun w _ => mul_right_comm _ _ _

theorem Maps.rename {a : Matrix P.X Q.X F} {b : Matrix P.Y Q.Y F} {c : Matrix P.Z Q.Z F}
    (f : Maps P Q a b c)
    (x : S.X ≃ P.X) (y : S.Y ≃ P.Y) (z : S.Z ≃ P.Z)
    (i : T.X ≃ Q.X) (j : T.Y ≃ Q.Y) (k : T.Z ≃ Q.Z)
    (hs : ∀ u v w, S.val u v w = P.val (x u) (y v) (z w))
    (ht : ∀ u v w, T.val u v w = Q.val (i u) (j v) (k w)) :
    Maps S T (a.submatrix x i) (b.submatrix y j) (c.submatrix z k) := by
  intro u v w
  rw [ht,f]
  simp only [eval,submatrix_apply,hs]
  rw [← Equiv.sum_comp x]
  refine sum_congr rfl fun g _ => ?_
  rw [← Equiv.sum_comp y]
  exact sum_congr rfl fun d _ => (Equiv.sum_comp z _).symm

def unpair (P Q : Tri F) : (P.box Q).Idx ≃ P.Idx × Q.Idx :=
  ⟨fun z => ((z.1.1,z.2.1.1,z.2.2.1),z.1.2,z.2.1.2,z.2.2.2),
    fun z => ((z.1.1,z.2.1),(z.1.2.1,z.2.2.1),z.1.2.2,z.2.2.2),fun _ => rfl,fun _ => rfl⟩

theorem Maps.box {a : Matrix P.X Q.X F} {b : Matrix P.Y Q.Y F} {c : Matrix P.Z Q.Z F}
    {d : Matrix S.X T.X F} {e : Matrix S.Y T.Y F} {g : Matrix S.Z T.Z F}
    (f : Maps P Q a b c) (h : Maps S T d e g) :
    Maps (P.box S) (Q.box T) (a ⊗ₖ d) (b ⊗ₖ e) (c ⊗ₖ g) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ ⟨k,z⟩
  change Q.val i j k * T.val x y z = _
  rw [f,h,eval_prod,eval_prod,eval_prod,← Equiv.sum_comp (unpair P S).symm,Finset.sum_mul]
  conv_rhs => rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun v _ => ?_
  change _ = (P.triple u * S.triple v) * ((a u.1 i * d v.1 x) * ((b u.2.1 j * e v.2.1 y) * (c u.2.2 k * g v.2.2 z)))
  ring

end Tri
end WLMI.Weave
end

/-! # A costed restriction with one distinguished leg -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Weave
open Function Finset Model Model.Build WLMI.Flag
variable {K X Y Z W : Type} [Field K] [DecidableEq K] {l m n h t u v d : ℕ}
open Matrix
open scoped Kronecker
variable {p q a b : ℕ}

namespace Tri
variable {P Q S T : Tri (R K l)}

def Change (P Q : Tri (R K l)) (p q : ℕ) : Prop :=
  Q.size ≤ P.size ∧
  ∃ (x : Matrix P.X Q.X (R K l)) (y : Matrix P.Y Q.Y (R K l)) (z : Matrix P.Z Q.Z (R K l)),
    Maps P Q x y z ∧ Wire x (p*P.size) ∧ Wire y q ∧ Wire z q

theorem Change.relax (h : Change P Q p q) (hp : p ≤ a) (hq : q ≤ b) :
    Change P Q a b := by
  obtain ⟨hl,x,y,z,hm,hx,hy,hz⟩ := h
  exact ⟨hl,x,y,z,hm,hx.mono (Nat.mul_le_mul_right _ hp),hy.mono hq,hz.mono hq⟩

theorem Change.congr (h : Change P Q p q) (g : S.Iso P) (f : T.Iso Q) :
    Change S T p q := by
  obtain ⟨hl,x,y,z,hm,hx,hy,hz⟩ := h
  rw [← f.size,← g.size] at hl
  rw [← g.size] at hx
  obtain ⟨i,j,k,g⟩ := g; obtain ⟨u,v,w,f⟩ := f
  exact ⟨hl,_,_,_,hm.rename i j k u v w g f,hx.rename i u,hy.rename j v,hz.rename k w⟩

theorem small {I J M N : Type} [Fintype I] [Fintype J] [Fintype M] [Fintype N]
    [Nonempty I] [Nonempty N] {X : Matrix I J (R K l)} {Y : Matrix M N (R K l)}
    (h : Wire X q) (f : Wire Y b) : Wire (X ⊗ₖ Y) (2*q*b) := by
  refine (h.kr f Fintype.card_pos Fintype.card_pos).mono ?_
  have h₁ := Nat.mul_le_mul_left b (show count I ≤ q from by have := h.dims; omega)
  have h₂ := Nat.mul_le_mul_left q (show count N ≤ b from by have := f.dims; omega)
  nlinarith

theorem Change.box (h : Change P Q p q) (g : Change S T a b) :
    Change (P.box S) (Q.box T) (p+a) (2*q*b) := by
  obtain ⟨hl,x,y,z,hm,hx,hy,hz⟩ := h
  obtain ⟨gl,r,s,t,gm,gx,gy,gz⟩ := g
  refine ⟨by rw [box_size,box_size]; exact Nat.mul_le_mul hl gl,
    _,_,_,hm.box gm,(hx.kr gx P.size_pos T.size_pos).mono ?_,small hy gy,small hz gz⟩
  rw [box_size]
  change a*S.size*P.size + p*P.size*T.size ≤ _
  nlinarith [Nat.mul_le_mul_left (p*P.size) gl]

end Tri

def Rel (P Q : Shape (R K l)) (p q : ℕ) : Prop :=
  Quotient.liftOn₂ P Q (fun u v => Tri.Change u v p q) fun _ _ _ _ h g =>
    propext ⟨fun f => f.congr (Tri.Iso.symm h) (Tri.Iso.symm g),fun f => f.congr h g⟩

namespace Rel
variable {P Q S T : Shape (R K l)}

theorem of_change {U V : Tri (R K l)} (h : U.Change V p q) : Rel (shape U) (shape V) p q := h

theorem size (h : Rel P Q p q) : Q.size ≤ P.size := by
  revert h; exact Quotient.inductionOn₂ P Q fun _ _ h => (show Tri.Change .. from h).1

theorem mono (h : Rel P Q p q) (hp : p ≤ a) (hq : q ≤ b) : Rel P Q a b := by
  revert h; exact Quotient.inductionOn₂ P Q fun _ _ h => Tri.Change.relax h hp hq

theorem mul (h : Rel P Q p q) (g : Rel S T a b) : Rel (P*S) (Q*T) (p+a) (2*q*b) := by
  revert h g
  induction P using Quotient.inductionOn with
  | _ P => exact Quotient.inductionOn₃ Q S T fun _ _ _ h g => Tri.Change.box h g

end Rel
end WLMI.Weave
end
