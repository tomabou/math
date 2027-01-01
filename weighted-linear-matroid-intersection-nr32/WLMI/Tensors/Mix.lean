import WLMI.ColorHeight.Local
import WLMI.Tensors.WireGrowth
import Mathlib.LinearAlgebra.Vandermonde

/-! # A product of tensors indexed by a finite type -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Weave
open Function Finset Model Model.Build WLMI.Flag
variable {K X Y Z W : Type} [Field K] [DecidableEq K] {l m n h t u v d : ℕ}
variable {F : Type*} [CommRing F]
open scoped Classical
variable {I J M L : Type}

abbrev Tri.family [Fintype I] (P : I → Tri F) : Tri F := tri
  fun (x : ∀ i, (P i).X) (y : ∀ i, (P i).Y) (z : ∀ i, (P i).Z) =>
    ∏ i, (P i).val (x i) (y i) (z i)

abbrev Tri.word (P : Tri F) (n : ℕ) := Tri.family fun _ : Fin n => P

abbrev Tri.rev (P : Tri F) := tri fun j i k => P.val i j k

theorem Tri.Iso.rev {P Q : Tri F} (f : P.Iso Q) : P.rev.Iso Q.rev := by
  obtain ⟨a,b,c,h⟩ := f
  exact ⟨b,a,c,fun i j k => h j i k⟩

theorem Tri.Maps.rev {P Q : Tri F} {a : Matrix P.X Q.X F}
    {b : Matrix P.Y Q.Y F} {c : Matrix P.Z Q.Z F} (h : Tri.Maps P Q a b c) :
    Tri.Maps P.rev Q.rev b a c := by
  intro i j k
  apply (h j i k).trans
  unfold Tri.eval
  rw [sum_comm]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
  exact congrArg (· * c w k) (mul_right_comm _ _ _)

end WLMI.Weave
end

/-! # A large set of label words with exactly the same weight -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Weave
open Function Finset Model Model.Build WLMI.Flag
variable {K X Y Z W : Type} [Field K] [DecidableEq K] {l m n h t u v d : ℕ}
variable {F : Type*} [CommRing F]
open scoped Classical
variable {I J M L : Type}

variable [Fintype I] [Nonempty I] {f : I → Bool}

theorem thick [Fintype J] [Nonempty J] [DecidableEq J] (f : I → J) :
    ∃ j, count I ≤ count J * count {i // f i = j} := by
  obtain ⟨j,_,hh⟩ := exists_max_image univ (fun j => count {i // f i = j}) univ_nonempty
  refine ⟨j,?_⟩
  have h := (Fintype.sum_fiberwise f (fun _ => (1:ℕ))).symm.trans_le (sum_le_sum
    (s:=univ) (g:=fun _ => count {i // f i = j}) (fun k hk => by simpa [count] using hh k hk))
  simpa [count] using h

def bit (b : Bool) : ℕ := if b then 1 else 0

def wtFlag (f : I → Bool) (x : Fin n → I) : Fin (n+1) :=
  ⟨∑ t, bit (f (x t)), Nat.lt_succ_of_le (by
    have h : ∑ t, bit (f (x t)) ≤ ∑ _ : Fin n, (1:ℕ) :=
      sum_le_sum fun _ _ => by unfold bit; split <;> omega
    simpa using h)⟩

def hot (f : I → Bool) (n : ℕ) := (thick (@wtFlag n I f)).choose
abbrev Bin (f : I → Bool) (n : ℕ) := {w : Fin n → I // wtFlag f w = hot f n}

theorem bin_lo (f : I → Bool) (n : ℕ) :
    count I ^ n ≤ (n+1) * count (Bin f n) := by
  have e : count (Fin n → I) = count I ^ n := by simp [count]
  have g : count (Fin (n+1)) = n+1 := Fintype.card_fin _
  rw [← e]
  exact ((thick (@wtFlag n I f)).choose_spec.trans (le_of_eq
    (congrArg (fun b => b * count (Bin f n)) g)))

theorem bin_hi (f : I → Bool) (n : ℕ) :
    count (Bin f n) ≤ count I ^ n := by
  simpa only [count,Fintype.card_fun,Fintype.card_fin] using
    Fintype.card_le_of_injective (Subtype.val : Bin f n → Fin n → I) Subtype.val_injective

instance bin_nonempty (f : I → Bool) (n : ℕ) : Nonempty (Bin f n) := by
  have h : 0 < (n+1)*count (Bin f n) := lt_of_lt_of_le (pow_pos Fintype.card_pos _) (bin_lo ..)
  exact Fintype.card_pos_iff.mp (Nat.pos_of_mul_pos_left h)

abbrev Labels (f : I → Bool) (n : ℕ) := Bin f n × Bin f n

theorem labels_hi (f : I → Bool) (n : ℕ) :
    count (Labels f n) ≤ (count I ^ 2)^n := by
  unfold count; rw [Fintype.card_prod,← pow_mul,mul_comm 2,pow_mul,pow_two]
  exact Nat.mul_le_mul (bin_hi ..) (bin_hi ..)

theorem labels_lo (f : I → Bool) (n : ℕ) :
    (count I ^ 2)^n ≤ count (Labels f n)*(n+1)^2 := by
  unfold count; rw [Fintype.card_prod,← pow_mul,mul_comm 2,pow_mul]
  have h := Nat.pow_le_pow_left (bin_lo f n) 2
  unfold count at h; rw [mul_pow,mul_comm,pow_two (Fintype.card _)] at h; exact h

abbrev Slots (n : ℕ) := Bool × Fin n
def face (f : I → Bool) (b : Bool) (i : I) : Bool := if b then f i else !(f i)
def label (x : Labels f n) (i : Slots n) : I := if i.1 then x.1.val i.2 else x.2.val i.2
def up (x : Labels f n) (i : Slots n) := face f i.1 (label x i)

theorem labels_ext {x y : Labels f n} (h : ∀ i, label x i = label y i) : x = y :=
  Prod.ext (Subtype.ext (funext fun i => h (true,i))) (Subtype.ext (funext fun i => h (false,i)))

theorem count_true (x : Labels f n) : ∑ i, bit (up x i) = n := by
  have h : ∑ t, bit (f (x.1.val t)) = ∑ t, bit (f (x.2.val t)) :=
    congrArg Fin.val (x.1.property.trans x.2.property.symm)
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [label,up,face,ite_true,Bool.false_eq_true,ite_false]
  rw [h,← sum_add_distrib]
  simp [show ∀ b, bit b + bit (!b) = 1 from fun b => by cases b <;> rfl]

theorem count_false (x : Labels f n) : ∑ i, bit (!up x i) = n := by
  have h : ∑ i, bit (up x i) + ∑ i, bit (!up x i) = 2*n := by
    rw [← sum_add_distrib]
    simp [Slots,show ∀ b, bit b + bit (!b) = 1 from fun b => by cases b <;> rfl]
  rw [count_true] at h; omega

theorem same_class {x y : Labels f n}
    (h : ∀ i, label x i ≠ label y i → bit (up x i) < bit (up y i)) : x = y := by
  have le (i) (_ : i ∈ univ) : bit (up x i) ≤ bit (up y i) := by
    by_cases e : label x i = label y i
    · simp only [up,e,le_refl]
    · exact (h i e).le
  have he := (sum_eq_sum_iff_of_le le).mp ((count_true x).trans (count_true y).symm)
  exact labels_ext fun i => by_contra fun bad => (h i bad).ne (he i (mem_univ _))

end WLMI.Weave
end

/-!
# Extracting the equal-weight diagonal blocks

The two triangular errors point in opposite directions. On a layer of
exactly fixed weight both are excluded by a strict inequality.
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Weave
open Function Finset Model Model.Build WLMI.Flag
variable {K X Y Z W : Type} [Field K] [DecidableEq K] {l m n h t u v d : ℕ}
variable {F : Type*} [CommRing F]
open scoped Classical
variable {I J M L : Type}

variable {S : Bool → Tri F} {P Q T : Tri F} {f : I → Bool}

abbrev which (P Q : Tri F) (b : Bool) := if b then P else Q

structure Stair (S : Bool → Tri F) (P Q : Tri F) (f : I → Bool) where
  x : ∀ b i, (which P Q (face f b i)).X → (S b).X
  y : ∀ b i, (which P Q (face f b i)).Y → (S b).Y
  z : ∀ b i, (which P Q (face f b i)).Z → (S b).Z
  diag : ∀ b i u v w,
    (S b).val (x b i u) (y b i v) (z b i w) = (which P Q (face f b i)).val u v w
  upper : ∀ b i j a v w, i ≠ j → (S b).val a (y b i v) (z b j w) ≠ 0 →
    bit (face f b j) < bit (face f b i)

structure Sectors (I : Type) (S T : Tri F) where
  x : I → T.X → S.X
  y : I → T.Y → S.Y
  z : I → T.Z → S.Z
  diag : ∀ i u v w, S.val (x i u) (y i v) (z i w) = T.val u v w
  off : ∀ i j, i ≠ j → ∀ a v w, S.val a (y i v) (z j w) = 0

variable [Fintype I] [Nonempty I]

end WLMI.Weave
end

/-! # A costed interpolation matrix on a short prefix of the alphabet -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Weave
open Function Finset Model Model.Build WLMI.Flag
variable {K X Y Z W : Type} [Field K] [DecidableEq K] {l m n h t u v d : ℕ}

open Gauss Matrix

def bits (w : Word n) : Word l := fun i =>
  if h : i.val < n then w ⟨i.val,h⟩ else false

theorem bits_inj (hn : n ≤ l) : Injective (@bits l n) := by
  intro x y he
  ext i
  have hh := congrFun he (Fin.castLE hn i)
  simpa [bits,i.isLt] using hh

theorem ready_bits (w : Word n) :
    Ready (shade (bits w : Word l) : R K l) (2+n*10) := by
  let b : Fin l → R K l := fun i s => if bits w i then s.val i else 0
  let S := univ.filter fun i : Fin l => i.val < n
  have hb (i) : Ready (b i) 7 := by
    by_cases h : bits (l:=l) w i = true
    · simpa only [b,h,ite_true] using (Ready.read (K:=K) i)
    · simp only [b,h]; exact Ready.zero.mono (by decide)
  have hc : S.card ≤ n := by
    apply le_trans (b:=#(univ : Finset (Fin n))) _ (by simp)
    rw [← Finset.card_attach (s:=S)]
    exact Finset.card_le_card_of_injOn (fun i => (⟨i.val.val,(mem_filter.mp i.property).2⟩ : Fin n))
      (by simp) (by intro i _ j _ he; exact Subtype.ext (Fin.ext (congrArg (fun k : Fin n => k.val) he)))
  have he : shade (K:=K) (bits w : Word l) = ∑ i ∈ S, b i := by
    ext s; simp only [shade,letter,sumRange_eq,Finset.sum_apply,b]
    symm
    refine sum_subset (filter_subset ..) ?_
    intro i hi hn
    have h : ¬ i.val < n := fun h => hn (mem_filter.mpr ⟨hi,h⟩)
    simp [bits,h]
  rw [he]
  exact (Ready.sum hb S).mono (by omega)

theorem few (hn : n ≤ 2^l) :
    ∃ a : Fin n → R K l, (∀ i, Ready (a i) (2+n*10)) ∧
      ∀ s, Injective (fun i => a i s) := by
  rcases le_total l n with h|h
  · obtain ⟨x,c,d⟩ := palette (K:=K) hn
    exact ⟨x,fun i => (c i).mono (by omega),d⟩
  · obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α:=Fin n) (β:=Word n)
      (by rw [Fintype.card_fin,word_card]; exact Nat.lt_two_pow_self.le)
    exact ⟨_,fun i => ready_bits (f i),fun s => s.property.comp ((bits_inj h).comp f.injective)⟩

def simple (n : ℕ) : Scheme K (2*n) (200*(n+1)) := by
  constructor
  intro j hj h
  apply MM.elementary.limit
  have hh := Nat.mul_le_mul_right (j*j) h
  have h' := Nat.mul_le_mul_right j (show 1 ≤ j from hj)
  ring_nf at *; omega

def area (n : ℕ) := 100000*(n+1)^5

def inverseAt (hn : 0 < n) (i j : Fin n)
    (f : Fin n → Fin n → Alphabet K l → K)
    (p : ∀ i j, Build K (f i j) (2+n*(2+n*10+3))) :
    Build K (fun s => (Gauss.eliminate (simple (K:=K) n) hn le_rfl le_rfl).inv
      (Matrix.of (fun u v => f u v s)) i j) (area n) := by
  let t := 2+n*(2+n*10+3)
  let g := fun (s : Alphabet K l) => Matrix.of (fun u v => f u v s)
  let R₀ := Gauss.eliminate (simple (K:=K) n) hn le_rfl le_rfl
  let c : Build K g (1+n*(1+n*(t+14*Nat.clog 2 n+5)+14*Nat.clog 2 n+5)) :=
    staticWith (f:=fun s u v => f u v s) (.table n (.atom .kzero))
      (fun u => static (f:=fun s v => f u v s) (fun v => p u v))
  apply (Gauss.cell (c.seq R₀.code) (atom (.index i)) (atom (.index j))).limit
  have ht : Nat.clog 2 n ≤ n := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le
  unfold Gauss.bound Gauss.level area t
  have hb := Nat.mul_le_mul_right (n*n*n) ht
  have hd := Nat.mul_le_mul_right (n*n) ht
  have hh := Nat.mul_le_mul_right n ht
  ring_nf at *; omega

mirror_code WLMI.Weave.simple
mirror_code WLMI.Weave.inverseAt

theorem invert_entry (hn : 0 < n) (a : Fin n → R K l)
    (hc : ∀ i, Ready (a i) (2+n*10)) (hi : ∀ s, Injective fun i => a i s)
    (i j : Fin n) : Ready (fun s =>
      (vandermonde (fun u => a u s))⁻¹ i j) (area n) := by
  have h (u v : Fin n) := ((hc u).pow v.val).mono
    (show _ ≤ 2+n*(2+n*10+3) from Nat.add_le_add_left (Nat.mul_le_mul_right _ v.isLt.le) _)
  choose f he using h
  let z := fun (w : Twin.World) (s : Alphabet w.El l) =>
    Matrix.of fun u v => (f u v).val w s
  let e := fun w : Twin.World => Gauss.eliminate (simple (K:=w.El) n) hn le_rfl le_rfl
  let p : ScalarFamily l (area n) := {
    val := fun w s => (e w).inv (z w s) i j
    impl := fun w => inverseAt hn i j (fun u v => (f u v).val w) (fun u v => (f u v).impl w)
    twins := fun A B R => Twin.Proofs.WLMI.Weave.inverseAt R hn i j
      (fun u v => (f u v).val A) (fun u v => (f u v).val B)
      (fun u v => (f u v).impl A) (fun u v => (f u v).impl B)
      (fun u v => (f u v).twins A B R) }
  refine ⟨p,?_,fun s => ?_⟩
  · exact ScalarExpr.inverse (A:=fun s => vandermonde (fun u => a u s))
      (fun u v => (he u v).1) i j
  have hu : z s.w s.val = vandermonde (fun u => a u s) := by
    ext u v
    exact (he u v).2 s
  change (e s.w).inv (z s.w s.val) i j = _
  rw [hu,((e s.w).spec _).inverse (det_vandermonde_ne_zero_iff.mpr (hi s))]

end WLMI.Weave
end

/-! # Exact recovery of monomial coefficients in every characteristic -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Weave
open Function Finset Model Model.Build WLMI.Flag
variable {K X Y Z W : Type} [Field K] [DecidableEq K] {l m n h t u v d : ℕ}
variable {F : Type*} [CommRing F]
open scoped Classical
variable {I J M L : Type}

open Matrix

theorem leading (x : Fin (n+1) → K) (h : Injective x) (i : Fin (n+1)) :
    (vandermonde x)⁻¹ (Fin.last n) i ≠ 0 := by
  have hd := (det_vandermonde_ne_zero_iff.mpr h).isUnit
  rw [nonsing_inv_apply _ hd,Matrix.smul_apply,smul_eq_mul,adjugate_fin_succ_eq_det_submatrix,
    Fin.succAbove_last]
  have e : (vandermonde x).submatrix i.succAbove Fin.castSucc =
      vandermonde (x ∘ i.succAbove) := rfl
  rw [e]
  exact mul_ne_zero (Units.ne_zero _) (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (det_vandermonde_ne_zero_iff.mpr (h.comp Fin.succAbove_right_injective)))

structure Grid (K : Type) [Field K] [DecidableEq K] (l n : ℕ) where
  tone : Fin n → R K l
  coef : Fin n → Fin n → R K l
  basic : ∀ i, Ready (tone i) (2+n*10)
  cost : ∀ i j, Ready (coef i j) (area n)
  exact : ∀ x y : Fin n, ∑ i, coef x i * (tone i)^y.val = delta x y
  lead : ∀ x : Fin n, x.val+1=n → ∀ i s, coef x i s ≠ 0

theorem grid (hn : 1 ≤ n) (hl : n ≤ 2^l) : Nonempty (Grid K l n) := by
  obtain ⟨a,c,h⟩ := few (K:=K) hl
  refine ⟨⟨a,_,c,invert_entry hn a c h,?_,?_⟩⟩
  · intro x y
    ext s
    simp only [Finset.sum_apply,Pi.mul_apply,Pi.pow_apply]
    change ((vandermonde (fun i => a i s))⁻¹ * vandermonde (fun i => a i s)) x y = _
    rw [nonsing_inv_mul _ (det_vandermonde_ne_zero_iff.mpr (h s)).isUnit,one_apply]
    by_cases e : x = y
    · simp [e]
    · rw [ite_eq_right e,delta_ne e]; rfl
  · intro x hx i s
    cases n with
    | zero => omega
    | succ n =>
      rw [show x = Fin.last n from Fin.ext (by simp; omega)]
      exact leading _ (h s) i

namespace Grid
variable (G : Grid K l n)

theorem monomial (x : Fin n) (k : ℕ) (h : k < n) :
    ∑ i, G.coef x i * G.tone i ^ k = delta x.val k := by
  rw [G.exact x ⟨k,h⟩]
  by_cases h' : x.val = k
  · rw [h',delta_self,show x = ⟨k,h⟩ from Fin.ext h',delta_self]
  · rw [delta_ne h',delta_ne (show x ≠ ⟨k,h⟩ from mt (congrArg Fin.val) h')]

theorem fast (i : Fin n) (k : ℕ) (hk : k ≤ n) :
    Ready (G.tone i ^ k) (area n) := by
  apply ((G.basic i).pow k).mono
  unfold area
  have := Nat.mul_le_mul_right n hk
  ring_nf at *; omega

end Grid
end WLMI.Weave
end

/-! # Convolution in one coordinate with fully charged transformations -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Weave
open Function Finset Model Model.Build WLMI.Flag
variable {K X Y Z W : Type} [Field K] [DecidableEq K] {l m n h t u v d : ℕ}
variable {F : Type*} [CommRing F]
open scoped Classical
variable {I J M L : Type}
open Matrix
variable {a b c q : ℕ}

abbrev conv (a b : ℕ) [NeZero a] [NeZero b] : Tri F :=
  tri fun (i : Fin a) (j : Fin b) (k : Fin (a+b)) => delta (i.val+j.val) k.val

def spanCost (n t : ℕ) := 1+n+n+n*n*(t+2)

theorem broad {P Q : Tri (R K l)} {u : Matrix P.X Q.X (R K l)}
    {v : Matrix P.Y Q.Y (R K l)} {w : Matrix P.Z Q.Z (R K l)}
    (h : Tri.Maps P Q u v w) (hh : Q.size ≤ P.size)
    (hx : P.size ≤ n) (hy : count P.Y ≤ n) (hz : count P.Z ≤ n)
    (hy' : count Q.Y ≤ n) (hz' : count Q.Z ≤ n)
    (hu : ∀ i j, Ready (u i j) t) (hv : ∀ i j, Ready (v i j) t) (hw : ∀ i j, Ready (w i j) t) :
    Rel (shape P) (shape Q) (spanCost n t) (spanCost n t) := by
  apply Rel.of_change
  refine ⟨hh,u,v,w,h,(Wire.full hu).mono ?_,(Wire.full hv).mono ?_,(Wire.full hw).mono ?_⟩
  · apply le_trans _ (Nat.le_mul_of_pos_right _ P.size_pos)
    unfold spanCost
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left hx _) (hh.trans hx))
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul hx (hh.trans hx)))
  · exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left hy _) hy')
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul hy hy'))
  · exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left hz _) hz')
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul hz hz'))

theorem Tri.Maps.diag {P : Tri F} [Fintype I] [Nonempty I]
    {x : Matrix I P.X F} {y : Matrix I P.Y F} {z : Matrix I P.Z F}
    (h : ∀ i j k, P.val i j k = ∑ s, x s i*y s j*z s k) :
    Tri.Maps (diagonal I) P x y z := by
  intro i j k; rw [diag_eval]; exact h ..

section
variable [NeZero a] [NeZero b]

end

end WLMI.Weave
end

/-! # Independent copies of a form and coefficient selection -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Weave
open Function Finset Model Model.Build WLMI.Flag
variable {K X Y Z W : Type} [Field K] [DecidableEq K] {l m n h t u v d : ℕ}
variable {F : Type*} [CommRing F]
open scoped Classical
variable {I J M L : Type}
open Matrix
variable {a b c q : ℕ}

variable [Fintype I] [Nonempty I] {P Q : Tri F}

theorem Tri.eval_diag (P : Tri F) (x : I × P.X → F) (y : I × P.Y → F)
    (z : I × P.Z → F) :
    ((diagonal I).box P).eval x y z =
    ∑ i, P.eval (fun a => x (i,a)) (fun a => y (i,a)) (fun a => z (i,a)) := by
  let D := diagonal I (F:=F)
  rw [Tri.eval_prod,← Equiv.sum_comp (D.unpair P).symm,Fintype.sum_prod_type]
  change ∑ t : I × I × I, ∑ r : P.Idx,
    (delta t.1 t.2.1 * delta t.1 t.2.2 * P.triple r) *
      (x (t.1,r.1) * (y (t.2.1,r.2.1) * z (t.2.2,r.2.2))) = _
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type,sum_eq_single i]
  · rw [sum_eq_single i,Tri.eval_prod]
    · simp
    · intro j _ h; simp [delta_ne (Ne.symm h)]
    · simp
  · intro j _ h; simp [delta_ne (Ne.symm h)]
  · simp

theorem Tri.Maps.plus
    {x : Matrix (I × P.X) Q.X F} {y : Matrix (I × P.Y) Q.Y F} {z : Matrix (I × P.Z) Q.Z F}
    (h : ∀ i j k, Q.val i j k =
      ∑ r, P.eval (fun a => x (r,a) i) (fun b => y (r,b) j) (fun c => z (r,c) k)) :
    Tri.Maps ((diagonal I).box P) Q x y z := by
  intro i j k; rw [Tri.eval_diag]; exact h ..

def sample (f : Y → X) (w : I → Y → F) : Matrix (I × X) Y F :=
  Matrix.of fun (i,u) v => delta u (f v) * w i v

theorem Tri.eval_sample (P : Tri F) (x : P.X) (y : P.Y) (z : P.Z) (a b c : F) :
    P.eval (fun i => delta i x * a) (fun j => delta j y * b) (fun k => delta k z * c) =
    a*b*c*P.val x y z := by
  unfold Tri.eval
  rw [sum_eq_single x]
  · rw [sum_eq_single y]
    · rw [sum_eq_single z]
      · simp; ring
      · intro k _ h; simp [delta_ne h]
      · simp
    · intro j _ h; simp [delta_ne h]
    · simp
  · intro i _ h; simp [delta_ne h]
  · simp

end WLMI.Weave
end
