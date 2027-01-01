import WLMI.Tensors.Transform
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Four elementary trilinear forms. The letters agree with Tunc, §2. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Weave
open Function Finset Model Model.Build WLMI.Flag
variable {K X Y Z W : Type} [Field K] [DecidableEq K] {l m n h t u v d : ℕ}
variable {F : Type*} [CommRing F]

open Classical in
def delta (x y : X) : F := if x=y then 1 else 0

@[simp] theorem delta_self (x : X) : delta (F:=F) x x = 1 := by simp [delta]
theorem delta_ne {x y : X} (h : x ≠ y) : delta (F:=F) x y = 0 := ite_eq_right h

@[simp] theorem delta_equiv (e : X ≃ Y) (x y : X) :
    delta (F:=F) (e x) (e y) = delta x y := by
  by_cases h : x = y
  · subst y; simp
  · rw [delta_ne h,delta_ne (e.injective.ne h)]

theorem delta_pair (x y : X × Y) : delta (F:=F) x y =
    delta x.1 y.1 * delta x.2 y.2 := by
  by_cases h : x.1 = y.1
  · by_cases k : x.2 = y.2
    · rw [Prod.ext h k]; simp
    · rw [delta_ne k,delta_ne (show x ≠ y by rintro rfl; contradiction),mul_zero]
  · rw [delta_ne h,delta_ne (show x ≠ y by rintro rfl; contradiction),zero_mul]

theorem ready_delta (x y : X) : Ready (delta (F:=R K l) x y) 2 := by
  unfold delta; split; exact Ready.one; exact Ready.zero

abbrev Index (n : ℕ) := Fin (max 1 n)
instance (n : ℕ) : NeZero (max 1 n) := ⟨by omega⟩

theorem card_idx (h : 1 ≤ n) : count (Index n) = n := by
  rw [count,Fintype.card_fin,max_eq_right h]

def port {I : Type} [Fintype I] (h : 1 ≤ n) (hi : count I = n) : I ≃ Index n :=
  Fintype.equivOfCardEq (hi.trans (card_idx h).symm)

variable (I : Type) [Fintype I] [Nonempty I]

abbrev sharedZ : Tri F := tri fun (x y : I) (_ : Unit) => delta x y
abbrev sharedY : Tri F := tri fun (x : I) (_ : Unit) (z : I) => delta x z
abbrev sharedX : Tri F := tri fun (_ : Unit) (y z : I) => delta y z
abbrev diagonal : Tri F := tri fun (x y z : I) => delta x y * delta x z
variable {I}

def A (n : ℕ) : Shape F := shape (sharedZ (Index n))
def B (n : ℕ) : Shape F := shape (sharedY (Index n))
def C (n : ℕ) : Shape F := shape (sharedX (Index n))
def D (n : ℕ) : Shape F := shape (diagonal (Index n))
def H (n : ℕ) : Shape F := D n * A n * B n * C n

theorem flip_B (n : ℕ) : (B n : Shape F).flip = A n := rfl
theorem flip_D (n : ℕ) : (D n : Shape F).flip = D n := by
  apply congr_shape
  exact ⟨Equiv.refl _,Equiv.refl _,Equiv.refl _,fun _ _ _ => mul_comm _ _⟩

theorem sharedZ_eq (hi : count I = n) : shape (sharedZ I : Tri F) = A n := by
  let e := port (show 1 ≤ n by rw [← hi]; exact Fintype.card_pos) hi
  apply congr_shape
  refine ⟨e,e,Equiv.refl Unit,?_⟩
  intro x y z
  change (delta x y : F) = delta (e x) (e y)
  simp

theorem A_mul (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (A (m*n) : Shape F) = A m * A n := by
  rw [← sharedZ_eq (I:=Index m × Index n) (by rw [count,Fintype.card_prod]; exact congrArg₂ (· * ·) (card_idx hm) (card_idx hn))]
  symm
  apply congr_shape
  refine ⟨Equiv.refl _,Equiv.refl _,Equiv.prodUnique Unit Unit,?_⟩
  intro x y z
  change (delta x.1 y.1 : F) * (delta x.2 y.2) = delta x y
  rw [delta_pair]

@[simp] theorem A_one : (A 1 : Shape F) = 1 := by
  rw [← sharedZ_eq (I:=Unit) (by simp [count])]
  apply congr_shape; refine ⟨Equiv.refl Unit,Equiv.refl Unit,Equiv.refl Unit,?_⟩
  rintro ⟨⟩ ⟨⟩ ⟨⟩
  change (delta () () : F) = 1; simp

theorem A_pow (hm : 1 ≤ m) (n : ℕ) : (A m : Shape F)^n = A (m^n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,ih,pow_succ,A_mul (Nat.one_le_pow n m hm) hm]

theorem sharedY_eq (hi : count I = n) : shape (sharedY I : Tri F) = B n := by
  let e := port (show 1 ≤ n by rw [← hi]; exact Fintype.card_pos) hi
  apply congr_shape
  refine ⟨e,Equiv.refl Unit,e,?_⟩
  intro x y z
  change (delta x z : F) = delta (e x) (e z)
  simp

theorem B_mul (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (B (m*n) : Shape F) = B m * B n := by
  rw [← sharedY_eq (I:=Index m × Index n) (by rw [count,Fintype.card_prod]; exact congrArg₂ (· * ·) (card_idx hm) (card_idx hn))]
  symm
  apply congr_shape
  refine ⟨Equiv.refl _,Equiv.prodUnique Unit Unit,Equiv.refl _,?_⟩
  intro x y z
  change (delta x.1 z.1 : F) * (delta x.2 z.2) = delta x z
  rw [delta_pair]

@[simp] theorem B_one : (B 1 : Shape F) = 1 := by
  rw [← sharedY_eq (I:=Unit) (by simp [count])]
  apply congr_shape; refine ⟨Equiv.refl Unit,Equiv.refl Unit,Equiv.refl Unit,?_⟩
  rintro ⟨⟩ ⟨⟩ ⟨⟩
  change (delta () () : F) = 1; simp

theorem B_pow (hm : 1 ≤ m) (n : ℕ) : (B m : Shape F)^n = B (m^n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,ih,pow_succ,B_mul (Nat.one_le_pow n m hm) hm]

theorem sharedX_eq (hi : count I = n) : shape (sharedX I : Tri F) = C n := by
  let e := port (show 1 ≤ n by rw [← hi]; exact Fintype.card_pos) hi
  apply congr_shape
  refine ⟨Equiv.refl Unit,e,e,?_⟩
  intro x y z
  change (delta y z : F) = delta (e y) (e z)
  simp

theorem C_mul (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (C (m*n) : Shape F) = C m * C n := by
  rw [← sharedX_eq (I:=Index m × Index n) (by rw [count,Fintype.card_prod]; exact congrArg₂ (· * ·) (card_idx hm) (card_idx hn))]
  symm
  apply congr_shape
  refine ⟨Equiv.prodUnique Unit Unit,Equiv.refl _,Equiv.refl _,?_⟩
  intro x y z
  change (delta y.1 z.1 : F) * (delta y.2 z.2) = delta y z
  rw [delta_pair]

@[simp] theorem C_one : (C 1 : Shape F) = 1 := by
  rw [← sharedX_eq (I:=Unit) (by simp [count])]
  apply congr_shape; refine ⟨Equiv.refl Unit,Equiv.refl Unit,Equiv.refl Unit,?_⟩
  rintro ⟨⟩ ⟨⟩ ⟨⟩
  change (delta () () : F) = 1; simp

theorem C_pow (hm : 1 ≤ m) (n : ℕ) : (C m : Shape F)^n = C (m^n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,ih,pow_succ,C_mul (Nat.one_le_pow n m hm) hm]

theorem diagonal_eq (hi : count I = n) : shape (diagonal I : Tri F) = D n := by
  let e := port (show 1 ≤ n by rw [← hi]; exact Fintype.card_pos) hi
  apply congr_shape
  refine ⟨e,e,e,?_⟩
  intro x y z
  change (delta x y * delta x z : F) = delta (e x) (e y) * delta (e x) (e z)
  simp

theorem D_mul (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (D (m*n) : Shape F) = D m * D n := by
  rw [← diagonal_eq (I:=Index m × Index n) (by rw [count,Fintype.card_prod]; exact congrArg₂ (· * ·) (card_idx hm) (card_idx hn))]
  symm
  apply congr_shape
  refine ⟨Equiv.refl _,Equiv.refl _,Equiv.refl _,?_⟩
  intro x y z
  change (delta x.1 y.1 * delta x.1 z.1 : F) * (delta x.2 y.2 * delta x.2 z.2) = delta x y * delta x z
  rw [delta_pair,delta_pair]; ring

@[simp] theorem D_one : (D 1 : Shape F) = 1 := by
  rw [← diagonal_eq (I:=Unit) (by simp [count])]
  apply congr_shape; refine ⟨Equiv.refl Unit,Equiv.refl Unit,Equiv.refl Unit,?_⟩
  rintro ⟨⟩ ⟨⟩ ⟨⟩
  change (delta () () * delta () () : F) = 1; simp

theorem D_pow (hm : 1 ≤ m) (n : ℕ) : (D m : Shape F)^n = D (m^n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,ih,pow_succ,D_mul (Nat.one_le_pow n m hm) hm]

end WLMI.Weave
end

/-! # Selection and copying of coordinates, as charged substitutions -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Weave
open Function Finset Model Model.Build WLMI.Flag
variable {K X Y Z W : Type} [Field K] [DecidableEq K] {l m n h t u v d : ℕ}
open Matrix
open scoped Kronecker
variable {p q a b : ℕ}

variable {F : Type*} [CommRing F]

theorem delta_symm (x y : X) : (delta x y : F) = delta y x := by
  by_cases h : x = y
  · subst y; rfl
  · rw [delta_ne h,delta_ne (Ne.symm h)]

@[simp] theorem sum_delta [Fintype X] (f : X → F) (x : X) :
    ∑ i, f i * delta i x = f x := by
  rw [sum_eq_single x]
  · simp
  · intro i _ h; rw [delta_ne h,mul_zero]
  · simp

@[simp] theorem delta_sum [Fintype X] (f : X → F) (x : X) :
    ∑ i, delta i x * f i = f x := by simp_rw [mul_comm (delta ..)]; rw [sum_delta]

def project (f : Y → X) : Matrix X Y F := Matrix.of (fun i j => delta i (f j))

theorem delta_inj (e : X ↪ Y) (x y : X) :
    delta (F:=F) (e x) (e y) = delta x y := by
  by_cases h : x = y
  · subst y; simp
  · rw [delta_ne h,delta_ne (e.injective.ne h)]

theorem diag_eval {I : Type} [Fintype I] [Nonempty I] (x y z : I → F) :
    (diagonal I).eval x y z = ∑ i, x i * y i * z i := by
  unfold Tri.eval
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single i]
  · rw [sum_eq_single i]
    · change delta i i * delta i i * x i * y i * z i = _
      rw [delta_self,one_mul,one_mul]
    · intro k _ h
      change delta i i * delta i k * x i * y i * z k = _
      simp [delta_ne (Ne.symm h)]
    · simp
  · intro j _ h; apply sum_eq_zero; intro k _
    change delta i j * delta i k * x i * y j * z k = _
    simp [delta_ne (Ne.symm h)]
  · simp

@[simp] theorem H_one : (H 1 : Shape F) = 1 := by simp [H]

end WLMI.Weave
end

/-! # Base change for a fixed integer tensor and permutation of the short legs -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Weave
open Function Finset Model Model.Build WLMI.Flag
variable {K X Y Z W : Type} [Field K] [DecidableEq K] {l m n h t u v d : ℕ}
variable {F : Type*} [CommRing F]

abbrev Tri.cast (P : Tri ℤ) (F : Type*) [CommRing F] : Tri F :=
  tri (fun i j k => (P.val i j k : F))

abbrev lift (P : Shape ℤ) (F : Type*) [CommRing F] : Shape F :=
  Quotient.liftOn P (fun p => shape (p.cast F)) fun _ _ h => by
    apply congr_shape
    obtain ⟨a,b,c,h⟩ := (show Tri.Iso _ _ from h)
    exact ⟨a,b,c,fun i j k => congrArg (Int.cast : ℤ → F) (h i j k)⟩

@[simp] theorem lift_size (P : Shape ℤ) : (lift P F).size = P.size :=
  Quotient.inductionOn P fun _ => rfl

@[simp] theorem lift_one : lift 1 F = 1 := by
  apply congr_shape; refine ⟨Equiv.refl _,Equiv.refl _,Equiv.refl _,fun _ _ _ => Int.cast_one⟩

@[simp] theorem lift_mul (P Q : Shape ℤ) : lift (P*Q) F = lift P F * lift Q F := by
  refine Quotient.inductionOn₂ P Q fun p q => ?_
  apply congr_shape
  exact ⟨Equiv.refl _,Equiv.refl _,Equiv.refl _,fun _ _ _ => Int.cast_mul ..⟩

@[simp] theorem lift_pow (P : Shape ℤ) (n : ℕ) : lift (P^n) F = lift P F ^ n := by
  induction n <;> simp [pow_succ, *]

@[simp] theorem lift_flip (P : Shape ℤ) : lift P.flip F = (lift P F).flip :=
  Quotient.inductionOn P fun _ => rfl

@[simp] theorem cast_delta (x y : X) : ((delta x y : ℤ) : F) = delta x y := by
  by_cases h : x = y <;> simp [delta,h]

@[simp] theorem lift_A : lift (A n) F = A n := by
  apply congr_shape; exact ⟨Equiv.refl _,Equiv.refl _,Equiv.refl _,fun x y _ => cast_delta x y⟩
@[simp] theorem lift_B : lift (B n) F = B n := by
  apply congr_shape; exact ⟨Equiv.refl _,Equiv.refl _,Equiv.refl _,fun x _ z => cast_delta x z⟩
@[simp] theorem lift_C : lift (C n) F = C n := by
  apply congr_shape; exact ⟨Equiv.refl _,Equiv.refl _,Equiv.refl _,fun _ y z => cast_delta y z⟩
@[simp] theorem lift_D : lift (D n) F = D n := by
  apply congr_shape
  refine ⟨Equiv.refl _,Equiv.refl _,Equiv.refl _,fun x y z => ?_⟩
  change (((delta x y * delta x z : ℤ)) : F) = delta x y * delta x z
  rw [Int.cast_mul,cast_delta x y,cast_delta x z]

@[simp] theorem lift_H : lift (H n) F = H n := by simp [H]

end WLMI.Weave
end

/-! # Polynomial and exponential bounds in the tensor power -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Weave
open Function Finset Model Model.Build WLMI.Flag
variable {K X Y Z W : Type} [Field K] [DecidableEq K] {l m n h t u v d : ℕ}
open Filter
variable {f g p q b v₁ v₂ : ℕ → ℕ}

def BoundedBy (b f : ℕ → ℕ) := ∃ d : ℕ, ∀ᶠ n in atTop, f n ≤ b n ^ d

def Poly (f : ℕ → ℕ) := BoundedBy (fun n => n) f
def Expo (f : ℕ → ℕ) := BoundedBy (fun n => 2^n) f
def Tiny (d : ℕ) (f : ℕ → ℕ) := ∀ᶠ n in atTop, f n ^ d ≤ 2^n
def Pos (f : ℕ → ℕ) := ∀ᶠ n in atTop, 1 ≤ f n

theorem BoundedBy.down (h : BoundedBy b f) (hg : ∀ᶠ n in atTop, g n ≤ f n) : BoundedBy b g := by
  obtain ⟨d,h⟩ := h
  exact ⟨d,(hg.and h).mono fun _ a => a.1.trans a.2⟩

theorem BoundedBy.mul (h : BoundedBy b f) (g' : BoundedBy b g) :
    BoundedBy b (fun n => f n * g n) := by
  obtain ⟨d,h⟩ := h
  obtain ⟨e,g'⟩ := g'
  refine ⟨d+e,?_⟩
  filter_upwards [h,g'] with n h g'; rw [pow_add]; exact Nat.mul_le_mul h g'

theorem BoundedBy.add (h : BoundedBy b f) (g' : BoundedBy b g)
    (hb : ∀ᶠ n in atTop, 2 ≤ b n) : BoundedBy b (fun n => f n + g n) := by
  obtain ⟨d,h⟩ := h
  obtain ⟨e,g'⟩ := g'
  refine ⟨max d e + 1,?_⟩
  filter_upwards [h,g',hb] with n h g' hb
  rw [pow_succ]
  have h₁ := h.trans (Nat.pow_le_pow_right (by omega) (le_max_left d e))
  have h₂ := g'.trans (Nat.pow_le_pow_right (by omega) (le_max_right d e))
  nlinarith

theorem BoundedBy.pow (h : BoundedBy b f) (k : ℕ) : BoundedBy b (fun n => f n ^ k) := by
  obtain ⟨d,h⟩ := h
  exact ⟨d*k,h.mono fun n hn => by rw [pow_mul]; exact Nat.pow_le_pow_left hn _⟩

theorem exp_top : ∀ᶠ n : ℕ in atTop, 2 ≤ 2^n :=
  (eventually_ge_atTop 1).mono fun _ hn => Nat.le_self_pow (by omega) _

theorem Poly.down (h : Poly f) (hg : ∀ᶠ n in atTop, g n ≤ f n) : Poly g :=
  BoundedBy.down h hg
theorem Poly.mul (h : Poly f) (g' : Poly g) : Poly (fun n => f n*g n) := BoundedBy.mul h g'
theorem Poly.add (h : Poly f) (g' : Poly g) : Poly (fun n => f n+g n) :=
  BoundedBy.add h g' (eventually_ge_atTop 2)
theorem Poly.pow (h : Poly f) (k : ℕ) : Poly (fun n => f n ^ k) := BoundedBy.pow h k

theorem Poly.const (k : ℕ) : Poly (fun _ => k) :=
  ⟨1,(eventually_ge_atTop k).mono fun _ h => by simpa⟩

theorem Poly.nat : Poly (fun n => n) := ⟨1,Eventually.of_forall fun _ => by simp⟩

theorem Poly.tiny (h : Poly f) (k : ℕ) : Tiny k f := by
  obtain ⟨d,hh⟩ := h.pow k
  have hu := (tendsto_pow_const_div_const_pow_of_one_lt d (by norm_num : (1:ℝ)<2)).eventually
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))
  filter_upwards [hh,hu] with n hh hu
  apply hh.trans
  have hb : (n:ℝ)^d < 2^n := by simpa using (div_lt_iff₀ (by positivity)).mp hu
  exact_mod_cast hb.le

theorem Poly.expo (h : Poly f) : Expo f :=
  ⟨1,(h.tiny 1).mono fun _ a => by simpa using a⟩
theorem Expo.down (h : Expo f) (hg : ∀ᶠ n in atTop, g n ≤ f n) : Expo g := BoundedBy.down h hg
theorem Expo.mul (h : Expo f) (g' : Expo g) : Expo (fun n => f n*g n) := BoundedBy.mul h g'
theorem Expo.add (h : Expo f) (g' : Expo g) : Expo (fun n => f n+g n) :=
  BoundedBy.add h g' exp_top
theorem Expo.pow (h : Expo f) (k : ℕ) : Expo (fun n => f n^k) := BoundedBy.pow h k
theorem Expo.const (k : ℕ) : Expo (fun _ => k) := (Poly.const k).expo
theorem Expo.nat : Expo (fun n => n) := Poly.nat.expo

theorem Expo.grow (a : ℕ) : Expo (fun n => a^n) := by
  refine ⟨a,Eventually.of_forall fun n => ?_⟩
  rw [← pow_mul,mul_comm, pow_mul]; exact Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _

theorem Tiny.expo (h : Tiny d f) (hd : 1 ≤ d) : Expo f :=
  ⟨1,h.mono fun _ a => by rw [pow_one]; exact (Nat.le_self_pow (by omega) _).trans a⟩

theorem Tiny.mul (h : Tiny (2*d) f) (g' : Tiny (2*d) g) : Tiny d (fun n => f n*g n) := by
  filter_upwards [h,g'] with n h g'
  rw [mul_pow]
  rw [mul_comm 2,pow_mul] at h g'
  nlinarith [sq_nonneg (f n^d - g n^d),
    (show 2*(f n^d*g n^d) ≤ (f n^d)^2+(g n^d)^2 from by
      rcases le_total (f n^d) (g n^d) with hl|hl <;> nlinarith)]

theorem Pos.mul (h : Pos f) (g' : Pos g) : Pos (fun n => f n*g n) :=
  (h.and g').mono fun _ h => Nat.mul_pos h.1 h.2
theorem Pos.const {a : ℕ} (h : 1 ≤ a) : Pos (fun _ => a) := Eventually.of_forall fun _ => h
theorem Pos.grow {a : ℕ} (h : 1 ≤ a) : Pos (fun n => a^n) :=
  Eventually.of_forall fun _n => Nat.one_le_pow _ _ h

end WLMI.Weave
end
