import WLMI.Tensors.Mix

/-!
# Digit separation by a sum of squares (Williams)

The exponents are ordinary natural numbers. They only index powers
of field elements. Only scalar operations on the field are needed.
-/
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

abbrev Digits (a d : ℕ) := Fin d → Fin a

def pad (a b : ℕ) := 3*(a+b)^2
def peak (a b d : ℕ) := d * pad a b
def width (a b d : ℕ) := 3*peak a b d + 1

def times (b : ℕ) (x : Fin a) (y : Fin b) := 2*x.val*(x.val+y.val)
def line (x : Fin a) (y : Fin b) := x.val*x.val+2*x.val*y.val

def xp (x : Digits a d) := ∑ t, (x t).val*(x t).val
def yp (x : Digits a d) (y : Digits b d) := ∑ t, line (x t) (y t)
def zp (x : Digits a d) (y : Digits b d) := ∑ t, (pad a b - times b (x t) (y t))

theorem times_le (x : Fin a) (y : Fin b) : times b x y ≤ pad a b := by
  have u : x.val ≤ a+b := by omega
  have v : x.val+y.val ≤ a+b := by omega
  unfold times pad
  nlinarith [Nat.mul_le_mul u v]

theorem line_le (x : Fin a) (y : Fin b) : line x y ≤ pad a b := by
  have u : x.val ≤ a+b := by omega
  have v : y.val ≤ a+b := by omega
  unfold line pad
  nlinarith [Nat.mul_le_mul u v,Nat.mul_le_mul u u]

theorem xp_le (x : Digits a d) (b : ℕ) : xp x ≤ peak a b d := by
  have h : xp x ≤ ∑ _ : Fin d, pad a b := by
    apply sum_le_sum; intro i _
    have : (x i).val ≤ a+b := by omega
    unfold pad; nlinarith
  simpa [peak] using h
theorem yp_le (x : Digits a d) (y : Digits b d) : yp x y ≤ peak a b d := by
  simpa [yp,peak] using sum_le_sum (s:=univ) (fun i _ => line_le (x i) (y i))
theorem zp_le (x : Digits a d) (y : Digits b d) : zp x y ≤ peak a b d := by
  simpa [zp,peak] using sum_le_sum (s:=univ) (fun i _ =>
    Nat.sub_le (pad a b) (times b (x i) (y i)))

def slotCost (x u : Fin a) (y z : Fin b) :=
  x.val*x.val + line u y + (pad a b - times b u z)

theorem slot_eq (x u : Fin a) (y z : Fin b) (h : x.val+y.val = u.val+z.val) :
    pad a b ≤ slotCost x u y z ∧ (pad a b = slotCost x u y z ↔ x = u) := by
  have ht := times_le u z
  have hg : slotCost x u y z + 2*x.val*u.val = pad a b + x.val*x.val + u.val*u.val := by
    unfold slotCost line
    have he := Nat.sub_add_cancel ht
    unfold times at he ⊢
    nlinarith [congrArg (u.val * ·) h]
  constructor
  · rcases le_total x.val u.val with hh|hh <;> nlinarith
  · rw [Fin.ext_iff]; constructor
    · intro he; rcases lt_trichotomy x.val u.val with h'|h'|h'
      · nlinarith
      · exact h'
      · nlinarith
    · intro he; rw [he] at hg; nlinarith

def Linked (x u : Digits a d) (y z : Digits b d) :=
  ∀ i, (x i).val+(y i).val = (u i).val+(z i).val

theorem match_iff {x u : Digits a d} {y z : Digits b d} (h : Linked x u y z) :
    peak a b d = xp x + yp u y + zp u z ↔ x = u := by
  have he : peak a b d = ∑ _ : Fin d, pad a b := by simp [peak]
  unfold xp yp zp
  rw [he,← sum_add_distrib,← sum_add_distrib]
  have hh (i : Fin d) (_ : i ∈ univ) := (slot_eq _ _ _ _ (h i)).1
  unfold slotCost at hh
  rw [sum_eq_sum_iff_of_le hh]
  exact ⟨fun he => funext fun i => (slot_eq _ _ _ _ (h i)).2.mp (he i (mem_univ i)),
    fun he i _ => (slot_eq _ _ _ _ (h i)).2.mpr (congrFun he i)⟩

def incl (x : Digits a d) (z : Digits b d) : Digits (a+b) d :=
  fun i => ⟨(x i).val+(z i).val, Nat.add_lt_add (x i).isLt (z i).isLt⟩

theorem terms [NeZero a] [NeZero b] (x u : Digits a d) (y z : Digits b d) :
    ((conv a b : Tri F).word d).val x y (incl u z) =
      if Linked x u y z then 1 else 0 := by
  change ∏ i, delta (F:=F) ((x i).val+(y i).val) ((u i).val+(z i).val) = _
  split
  · next h => exact prod_eq_one fun i _ => by rw [h i,delta_self]
  · next h =>
    obtain ⟨i,h⟩ := not_forall.mp h
    exact prod_eq_zero (mem_univ i) (delta_ne h)

end WLMI.Weave
end

/-! # Independent placement of a common input in the equal-weight sectors -/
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

variable [NeZero a] [NeZero b] [Fintype I] [Nonempty I]
  {S T : Tri F}

section
variable (s : Sectors I S T) (e : I ↪ Digits a d)

abbrev dock (a b d : ℕ) [NeZero a] [NeZero b] (S : Tri F) := S.box ((conv a b).word d)
abbrev free (I : Type) [Fintype I] [Nonempty I] (b d : ℕ) [NeZero b] (T : Tri F) :=
  (diagonal I).box (T.box (sharedX (Digits b d)))

def mx (x : (free I b d T).X) : (dock a b d S).X := (s.x x.1 x.2.1,e x.1)
def my (y : (free I b d T).Y) : (dock a b d S).Y := (s.y y.1 y.2.1,y.2.2)
def mz (z : (free I b d T).Z) : (dock a b d S).Z := (s.z z.1 z.2.1,incl (e z.1) z.2.2)

def fx (x : (free I b d T).X) := xp (e x.1)
def fy (y : (free I b d T).Y) := yp (e y.1) y.2.2
def fz (z : (free I b d T).Z) := zp (e z.1) z.2.2

theorem unshare (x : (free I b d T).X) (y : (free I b d T).Y) (z : (free I b d T).Z) :
    (free I b d T).val x y z = delta (peak a b d) (fx e x+fy e y+fz e z) *
      (dock a b d S).val (mx s e x) (my s y) (mz s e z) := by
  rcases x with ⟨i,x,_⟩; rcases y with ⟨j,y,v⟩; rcases z with ⟨k,z,w⟩
  change delta i j * delta i k * (T.val x y z * delta v w) =
    delta (peak a b d) (xp (e i)+yp (e j) v+zp (e k) w) *
    (S.val (s.x i x) (s.y j y) (s.z k z) * ((conv a b).word d).val (e i) v (incl (e k) w))
  rw [terms]
  by_cases hj : j = k
  · subst k
    by_cases hp : Linked (e i) (e j) v w
    · by_cases hi : i = j
      · subst j
        have hvw : v = w := funext fun t => Fin.ext (Nat.add_left_cancel (hp t))
        rw [ite_eq_left hp,(match_iff hp).mpr rfl,hvw,s.diag]
        simp
      · rw [delta_ne hi,delta_ne (mt (match_iff hp).mp (e.injective.ne hi))]
        simp
    · rw [ite_eq_right hp]
      by_cases hi : i = j
      · subst j
        have hvw : v ≠ w := by rintro rfl; exact hp (fun _ => rfl)
        simp [delta_ne hvw]
      · simp [delta_ne hi]
  · rw [s.off _ _ hj]
    by_cases hi : i = j
    · subst i; simp [delta_ne hj]
    · simp [delta_ne hi]

end

end WLMI.Weave
end

/-! # Costed separation, with either of the first two inputs shared -/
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

variable [NeZero a] [NeZero b] [Fintype I] [Nonempty I]
  {S T : Tri F}

def orient (r : Bool) (S : Tri F) := if r then S.rev else S

def shared (r : Bool) (n : ℕ) : Shape F := if r then B n else C n

theorem shared_pow (r : Bool) (hm : 1 ≤ m) (n : ℕ) :
    (shared r m : Shape F)^n = shared r (m^n) := by
  cases r; exact C_pow hm n; exact B_pow hm n

@[simp] theorem lift_shared (r : Bool) (n : ℕ) :
    lift (shared r n) F = shared r n := by
  cases r; exact lift_C; exact lift_B

@[simp] theorem shared_one (r : Bool) : (shared r 1 : Shape F) = 1 := by
  cases r; exact C_one; exact B_one

instance width_ne : NeZero (width a b d) := ⟨Nat.succ_ne_zero _⟩

variable {U V : Tri (R K l)}

end WLMI.Weave
end

/-! # From one pair of triangular changes to independent tensor powers -/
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

variable [NeZero a] [NeZero b] [Fintype I] [Nonempty I]
  {S T : Tri F}

def Split (r : Bool) (f : I → Bool) (U V : Shape ℤ) (t : ℕ) :=
  ∀ (l : ℕ), t ≤ 2^l → ∀ (K : Type) [Field K] [DecidableEq K],
    ∃ (S : Bool → Tri (R K l)) (P Q : Tri (R K l)),
      Nonempty (Stair S P Q f) ∧
      Rel (lift U (R K l)) (shape (orient r (S true))*shape (orient r (S false))) t t ∧
      shape (orient r P)*shape (orient r Q) = lift V (R K l) ∧
      V.size*(if r then count I ^ 2 else 1) ≤
        (shape (orient r (S true))*shape (orient r (S false))).size

variable {r : Bool} {f : I → Bool} {U V : Shape ℤ}

end WLMI.Weave
end

/-! # Two grids for separating a family with one shared input -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Weave
open Function Finset Model Model.Build WLMI.Flag
variable {K X Y Z W : Type} [Field K] [DecidableEq K] {l m n h t u v d : ℕ}
open Filter
variable {f g p q b v₁ v₂ : ℕ → ℕ}

variable {m c : ℕ} {r : Bool}

/-- An integer version of (1+1/z)^k ≤ z/(z−k). -/
theorem swell (a z k : ℕ) (hk : k ≤ z) :
    (a+a*z)^k * (z-k) ≤ (a*z)^k * z := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := Nat.mul_le_mul_right (a*z) (ih (by omega))
    rw [pow_succ,pow_succ]
    apply le_trans _ (h.trans_eq (by ring))
    rw [mul_assoc,mul_assoc]
    apply Nat.mul_le_mul_left
    rw [show z-k = z-(k+1)+1 by omega]
    have := Nat.mul_le_mul_left a (show z-(k+1) ≤ z by omega)
    nlinarith

theorem twice (a z k : ℕ) (hz : 0 < z) (hk : 2*k ≤ z) :
    (a+a*z)^k ≤ 2*(a*z)^k := by
  apply Nat.le_of_mul_le_mul_right _ hz
  calc
    _ ≤ (a+a*z)^k*(2*(z-k)) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ _ := by nlinarith [swell a z k (by omega)]

structure Mesh (m c : ℕ) (r : Bool) where
  a : ℕ → ℕ
  b : ℕ → ℕ
  k : ℕ → ℕ
  u : ℕ → ℕ
  ap : Pos a
  bp : Pos b
  up : Pos u
  aph : Poly a
  bph : Poly b
  kph : Poly k
  uk : Tiny c u
  powers : ∀ f, Poly f → Expo (fun n => f n ^ k n)
  room : ∀ᶠ n in atTop, m^n ≤ a n ^ k n
  bill : ∀ᶠ n in atTop, (a n+b n)^k n ≤ (m^n*(if r then u n else 1))*(2*a n)
  gain : ∀ᶠ n in atTop, m^n*(if r then u n else 1) ≤ b n ^ k n * (if r then 1 else u n)

theorem mesh (hm : 1 ≤ m) (hc : 1 ≤ c) (r : Bool) : Nonempty (Mesh m c r) := by
  let z := fun n : ℕ => 2*n+2
  let p := c*(m+1)
  let a := fun n => z n ^ p
  let b := fun n => z n ^ (if r then p+1 else p-1)
  let k := fun n => Nat.clog (a n) (m^n)
  let u := fun n => z n ^ k n
  have hp : 1 ≤ p := Nat.mul_pos hc (Nat.succ_pos _)
  have z₀ (n) : 2 ≤ z n := by unfold z; omega
  have a₀ (n) : z n ≤ a n := Nat.le_self_pow (by omega) _
  have a₂ (n) : 1 < a n := (z₀ n).trans (a₀ n)
  have b₀ (n) : 1 ≤ b n := Nat.one_le_pow _ _ (by have := z₀ n; omega)
  have hpz : Poly z := ((Poly.const 2).mul Poly.nat).add (Poly.const 2)
  have hpa : Poly a := hpz.pow p
  have hpb : Poly b := hpz.pow _
  have hk : ∀ᶠ n in atTop, k n ≤ n := by
    filter_upwards [eventually_ge_atTop m] with n hn
    exact Nat.clog_le_of_le_pow (Nat.pow_le_pow_left (show m ≤ a n by
      have := a₀ n; unfold z at this; omega) _)
  have h₁ (n) : m^n ≤ a n ^ k n := Nat.le_pow_clog (a₂ n) _
  have h₂ (n) : a n ^ k n ≤ a n * m^n := MM.padded_side (a₂ n) (pow_pos hm n)
  have hu : Tiny c u := by
    filter_upwards [hpa.tiny 1] with n h
    rw [pow_one] at h
    apply (Nat.pow_le_pow_iff_left (Nat.succ_ne_zero m)).mp
    calc
      (u n ^ c)^(m+1) = a n ^ k n := by
        unfold a p u; rw [← pow_mul,pow_right_comm]
      _ ≤ a n*m^n := h₂ n
      _ ≤ 2^n*(2^m)^n := Nat.mul_le_mul h (Nat.pow_le_pow_left Nat.lt_two_pow_self.le n)
      _ = _ := by rw [pow_succ (2^n),pow_right_comm 2 n m,mul_comm]
  refine ⟨⟨a,b,k,u,Eventually.of_forall fun n => (a₂ n).le,Eventually.of_forall b₀,
    Eventually.of_forall fun n => Nat.one_le_pow _ _ (by have := z₀ n; omega),
    hpa,hpb,Poly.nat.down hk,hu,?_,Eventually.of_forall h₁,?_,?_⟩⟩
  · rintro f ⟨d,hf⟩
    apply ((hu.expo hc).pow d).down
    filter_upwards [hf] with n hh
    unfold u
    rw [pow_right_comm]
    exact Nat.pow_le_pow_left (hh.trans (Nat.pow_le_pow_left (by unfold z; omega) _)) _
  · filter_upwards [hk] with n hk
    have hz : 0 < z n := by unfold z; omega
    have ht : 2*k n ≤ z n := by unfold z; omega
    cases r
    · have h : b n * z n = a n := by
        unfold b a; simp only [Bool.false_eq_true,ite_false,← pow_succ,Nat.sub_add_cancel hp]
      have hh := twice (b n) _ _ hz ht
      rw [h,add_comm] at hh
      simp only [Bool.false_eq_true,ite_false,mul_one]
      exact hh.trans ((Nat.mul_le_mul_left 2 (h₂ n)).trans_eq (by ring))
    · have h : a n * z n = b n := (pow_succ _ _).symm
      have hh := twice (a n) _ _ hz ht
      rw [h] at hh
      simp only [ite_true]
      rw [← h,mul_pow] at hh
      rw [← h]
      exact hh.trans ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_right (u n) (h₂ n))).trans_eq (by ring))
  · filter_upwards with n
    cases r
    · have h : b n * z n = a n := by
        unfold b a; simp only [Bool.false_eq_true,ite_false,← pow_succ,Nat.sub_add_cancel hp]
      simp only [Bool.false_eq_true,ite_false,mul_one,u,← mul_pow,h]; exact h₁ n
    · have h : a n * z n = b n := (pow_succ _ _).symm
      simp only [ite_true,mul_one,← h,mul_pow]
      exact Nat.mul_le_mul_right _ (h₁ n)

end WLMI.Weave
end

/-! # Uniform cost of the interpolation grids -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Weave
open Function Finset Model Model.Build WLMI.Flag
variable {K X Y Z W : Type} [Field K] [DecidableEq K] {l m n h t u v d : ℕ}
open Filter
variable {f g p q b v₁ v₂ : ℕ → ℕ}
variable {I : Type} [Fintype I] [Nonempty I]
  {m c : ℕ} {r : Bool} {φ : I → Bool} {U V : Shape ℤ}

def blocks (φ : I → Bool) (n : ℕ) := count (Labels φ n)
theorem blocks_pos (φ : I → Bool) : Pos (blocks φ) :=
  Eventually.of_forall fun _ => Fintype.card_pos
theorem blocks_max (φ : I → Bool) : Expo (blocks φ) :=
  (Expo.grow (count I^2)).down (Eventually.of_forall (labels_hi φ))

variable (M : Mesh m c r)

abbrev qGrid (n : ℕ) := width (M.a n) (M.b n) (M.k n)
abbrev nGrid (n : ℕ) := (M.a n + M.b n)^M.k n
abbrev gains (n : ℕ) := M.b n ^ M.k n
abbrev copies (n : ℕ) := m^n * (if r then M.u n else 1)
abbrev scale (n : ℕ) := 2*M.a n

theorem Mesh.qp : Poly (qGrid M) :=
  ((Poly.const 3).mul (M.kph.mul ((Poly.const 3).mul ((M.aph.add M.bph).pow 2)))).add
    (Poly.const 1)

theorem Mesh.positive : Pos (qGrid M) := Eventually.of_forall fun _ => Nat.succ_pos _
theorem Mesh.bill_exp : Expo (nGrid M) := M.powers _ (M.aph.add M.bph)
theorem Mesh.bill_pos : Pos (nGrid M) := M.ap.mono fun n hn =>
  Nat.one_le_pow _ _ (show 1 ≤ M.a n + M.b n by omega)
theorem Mesh.out_exp : Expo (gains M) := M.powers _ M.bph
theorem Mesh.out_pos : Pos (gains M) := M.bp.mono fun _ hn => Nat.one_le_pow _ _ hn
theorem Mesh.copy_exp (hc : 1 ≤ c) : Expo (copies M) := by
  apply (Expo.grow m).mul; cases r
  · exact Expo.const 1
  · exact M.uk.expo hc
theorem Mesh.copy_pos (hm : 1 ≤ m) : Pos (copies M) := by
  apply (Pos.grow hm).mul; cases r
  · exact Pos.const le_rfl
  · exact M.up

end WLMI.Weave
end

/-! # Paying for the convolution and returning all diagonal copies -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Weave
open Function Finset Model Model.Build WLMI.Flag
variable {K X Y Z W : Type} [Field K] [DecidableEq K] {l m n h t u v d : ℕ}
open Filter
variable {f g p q b v₁ v₂ : ℕ → ℕ}
variable {I : Type} [Fintype I] [Nonempty I]
  {m c : ℕ} {r : Bool} {φ : I → Bool} {U V : Shape ℤ}

abbrev err (M : Mesh m c r) := fun n => if r then M.u n else 1

theorem Mesh.err_pos (M : Mesh m c r) : Pos (err M) := by
  cases r
  · exact Pos.const le_rfl
  · exact M.up

abbrev toll (n : ℕ) := (n+1)^2

theorem toll_poly : Poly toll := (Poly.nat.add (Poly.const 1)).pow 2
theorem toll_pos : Pos toll := Eventually.of_forall fun n => Nat.one_le_pow _ _ (Nat.succ_pos n)

end WLMI.Weave
end

/-! # Triangular tensors with one exceptional diagonal block -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Weave
open Function Finset
variable {K X Y Z W : Type} [Field K] [DecidableEq K] {l m n h t u v d : ℕ}
variable {F : Type*} [CommRing F]
open scoped Classical
variable {I J M L : Type}

variable {S T P Q : Tri F}

structure Corner (J : Type) (S P Q : Tri F) where
  ax : P.X ≃ S.X
  ay : J → P.Y → S.Y
  az : J → P.Z → S.Z
  bx : Q.X ≃ S.X
  by' : Q.Y → S.Y
  bz : Q.Z → S.Z
  ordinary : ∀ i j x y z, S.val (ax x) (ay i y) (az j z) = delta i j * P.val x y z
  middle : ∀ x y z, S.val (bx x) (by' y) (bz z) = Q.val x y z
  cross : ∀ j x y z, S.val x (by' y) (az j z) = 0

theorem Corner.zero (a : Corner J S P Q) (i j : J) (h : i ≠ j) (x y z) :
    S.val x (a.ay i y) (a.az j z) = 0 := by
  obtain ⟨u,rfl⟩ := a.ax.surjective x
  rw [a.ordinary,delta_ne h,zero_mul]

abbrev both (S T : Tri F) (b : Bool) := if b then S else T.flip

def joinStair (a : Corner J S P Q) (b : Corner J T Q.flip P.flip) :
    Stair (both S T) P Q (@Option.isSome J) where
  x
    | true, some _ => a.ax
    | true, none => a.bx
    | false, some _ => b.ax
    | false, none => b.bx
  y
    | true, some i => a.ay i
    | true, none => a.by'
    | false, some i => b.az i
    | false, none => b.bz
  z
    | true, some i => a.az i
    | true, none => a.bz
    | false, some i => b.ay i
    | false, none => b.by'
  diag := by
    intro k i x y z
    cases k <;> cases i with
    | none => first | exact a.middle .. | exact b.middle ..
    | some i =>
      first
      | exact (a.ordinary i i _ _ _).trans (by rw [delta_self,one_mul] <;> rfl)
      | exact (b.ordinary i i _ _ _).trans (by rw [delta_self,one_mul]; rfl)
  upper := by
    intro k i j x y z hn he
    cases k <;> cases i <;> cases j
    · contradiction
    · exact Nat.lt_one_iff.mpr rfl
    · exact (he (b.cross ..)).elim
    · exact (he (b.zero _ _ (fun h => hn (congrArg some h.symm)) ..)).elim
    · contradiction
    · exact (he (a.cross ..)).elim
    · exact Nat.lt_one_iff.mpr rfl
    · exact (he (a.zero _ _ (fun h => hn (congrArg some h)) ..)).elim

def pairStair (a : Corner Unit S P Q) :
    Stair (fun _ => S) P Q (@id Bool) where
  x
    | true, true | false, false => a.ax
    | true, false | false, true => a.bx
  y
    | true, true | false, false => a.ay ()
    | true, false | false, true => a.by'
  z
    | true, true | false, false => a.az ()
    | true, false | false, true => a.bz
  diag := by
    intro k i x y z
    cases k <;> cases i <;> first
      | exact a.middle ..
      | exact (a.ordinary () () _ _ _).trans (by rw [delta_self,one_mul]; rfl)
  upper := by
    intro k i j x y z hn he
    cases k <;> cases i <;> cases j <;> first
      | contradiction
      | exact Nat.lt_one_iff.mpr rfl
      | exact (he (a.cross ..)).elim

end WLMI.Weave
end
