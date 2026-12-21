import WLMI.Circuits.DeckCopies
import WLMI.Circuits.Coefficients
import WLMI.Tensors.ApplyMaps

/-! # Arithmetic indices of the amplified long and short vectors -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open Weave Filter Function Finset
open scoped Classical

open Matrix
variable {K : Type} [Field K] {x y z i j k m n d a b t H L N : ℕ}

namespace Power
variable {r s u v w M h D : ℕ}

abbrev Box (H d : ℕ) := Fin d → Fin H
abbrev Flat (x y d : ℕ) := Fin (x^d) × Fin (y^d)

def digit (x i a : ℕ) := a / x^i % x
def code (U : Box H d) : ℕ := (finFunctionFinEquiv U).val
def digits (q : Fin (x^d)) : Box x d := finFunctionFinEquiv.symm q

theorem digit_code (U : Box H d) (i : Fin d) :
    digit H i (code U) = (U i).val :=
  congrArg (fun u => (u i).val) (finFunctionFinEquiv.symm_apply_apply U)

theorem code_lt (U : Box H d) : code U < H^d := (finFunctionFinEquiv U).isLt

theorem code_digits (q : Fin (x^d)) : code (digits q) = q.val :=
  congrArg Fin.val (finFunctionFinEquiv.apply_symm_apply q)

def within (x y H d a : ℕ) : Prop := ∀ i : Fin d, digit H i a < x*y

def xcoord (x y H d a : ℕ) := ∑ k : Fin d, (digit H k a / y) * x^k.val
def ycoord (y H d a : ℕ) := ∑ k : Fin d, (digit H k a % y) * y^k.val

variable (hxy : x*y ≤ H)
def combine (hxy : x*y ≤ H) (z : Flat x y d) : Box H d :=
  fun i => insidePair hxy (digits z.1 i) (digits z.2 i)

theorem digit_combine (z : Flat x y d) (i : Fin d) :
    digit H i (code (combine hxy z)) =
      (finProdFinEquiv (digits z.1 i,digits z.2 i)).val := by
  rw [digit_code]; rfl

theorem valid (z : Flat x y d) : within x y H d (code (combine hxy z)) := by
  intro i
  rw [digit_combine]
  exact (finProdFinEquiv _).isLt

theorem x_read (z : Flat x y d) :
    xcoord x y H d (code (combine hxy z)) = z.1.val := by
  apply Eq.trans _ (code_digits z.1)
  unfold xcoord
  apply sum_congr rfl
  intro i _
  rw [digit_combine]
  exact congrArg (· * x^i.val) (number_div (Equiv.refl _) (Equiv.refl _)
    (digits z.1 i,digits z.2 i))

theorem y_read (z : Flat x y d) :
    ycoord y H d (code (combine hxy z)) = z.2.val := by
  apply Eq.trans _ (code_digits z.2)
  unfold ycoord
  apply sum_congr rfl
  intro i _
  rw [digit_combine]
  exact congrArg (· * y^i.val) (number_mod (Equiv.refl _) (Equiv.refl _)
    (digits z.1 i,digits z.2 i))

theorem combine_inj : Injective (combine (d:=d) hxy) := by
  intro z v e
  exact Prod.ext (Fin.ext (by rw [← x_read hxy z,e,x_read]))
    (Fin.ext (by rw [← y_read hxy z,e,y_read]))

theorem cover (U : Box H d) (hu : within x y H d (code U)) :
    U ∈ Set.range (combine (d:=d) hxy) := by
  let a : Fin d → Fin (x*y) := fun i => ⟨digit H i (code U),hu i⟩
  let b := fun i => finProdFinEquiv.symm (a i)
  refine ⟨(finFunctionFinEquiv (fun i => (b i).1),finFunctionFinEquiv (fun i => (b i).2)),?_⟩
  funext i
  simp only [combine,digits,Equiv.symm_apply_apply,insidePair,b,Prod.mk.eta,Equiv.apply_symm_apply]
  exact Fin.ext (digit_code U i)

def address (x y H d i j : ℕ) : ℕ :=
  ∑ k : Fin d, (digit y k j+y * digit x k i)*H^k.val

theorem address_eq (z : Flat x y d) :
    address x y H d z.1 z.2 = code (combine hxy z) := rfl

end Power
end WLMI.Design
end

/-! # A convolution tensor with explicitly generated interpolation data -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open Weave Filter Function Finset
open scoped Classical
variable {C D : Scope} {m n d a b : ℕ → ℕ}
variable {U V W T : Band}
open Matrix
open scoped Kronecker
variable {P Q R S : Frame} {F G H L : Family}

open Nodes
variable {r : Bool} {J : Band}

structure Lattice where
  a : ℕ → ℕ
  b : ℕ → ℕ
  d : ℕ → ℕ
  pa : ∀ t, 1 ≤ a t
  pb : ∀ t, 1 ≤ b t
  sa : Poly a
  sb : Poly b
  sd : Poly d
  exp : ∀ f, Poly f → Expo (fun t => f t ^ d t)

namespace Lattice
variable (L : Lattice)

abbrev c (t : ℕ) := L.a t+L.b t
theorem sc : Poly L.c := L.sa.add L.sb
theorem pc (t : ℕ) : 1 ≤ L.c t := (L.pa t).trans (Nat.le_add_right ..)
abbrev A := Band.fin L.sa.expo L.pa
abbrev B := Band.fin L.sb.expo L.pb
abbrev Z := Band.fin L.sc.expo L.pc
abbrev unitForm := Frame.diag L.Z
abbrev grid : Frame :=
  ⟨L.A,L.B,L.Z,fun _ i j k => delta (i.val+j.val) k.val⟩

abbrev left : Mat L.Z L.A := fun p =>
  Matrix.of fun i j => (tone p i.val) ^ j.val
abbrev right : Mat L.Z L.B := fun p =>
  Matrix.of fun i j => (tone p i.val) ^ j.val
abbrev last : Mat L.Z L.Z := fun p =>
  Matrix.of fun i j => coefficient L.c p j.val i.val

theorem left_gen : Entries L.left := by
  intro C x y hx hy
  exact KG.pow (generate hx.nat) hy.nat
    (Fits.bound L.sa.expo (Eventually.of_forall fun p w => (y p w).isLt.le))

theorem right_gen : Entries L.right := by
  intro C x y hx hy
  exact KG.pow (generate hx.nat) hy.nat
    (Fits.bound L.sb.expo (Eventually.of_forall fun p w => (y p w).isLt.le))

theorem last_gen : Entries L.last := by
  intro C x y hx hy
  exact Nodes.get L.sc.expo hy.nat hx.nat (Eventually.of_forall fun p w => (y p w).isLt)

theorem maps : ∀ᶠ p in stages,
    (L.unitForm.form p).Maps (L.grid.form p) (L.left p) (L.right p) (L.last p) := by
  filter_upwards [exact_row L.sc] with p h
  let _ : NeZero (L.c p.t) := ⟨Nat.ne_of_gt (L.pc p.t)⟩
  apply Tri.Maps.diag (I:=Fin (L.c p.t)) (P:=L.grid.form p)
  intro i j k
  change delta (F:=p.K) (i.val+j.val) k.val =
    ∑ u : Fin (L.c p.t), tone p u ^ i.val * tone p u ^ j.val * coefficient L.c p k u
  rw [delta_symm,← h k _ (Nat.add_lt_add i.isLt j.isLt)]
  exact sum_congr rfl fun _ _ => by rw [pow_add,mul_comm]

theorem bank_short : Short L.unitForm L.d :=
  ⟨L.exp _ L.sc,L.exp _ L.sc,L.exp _ L.sc⟩
theorem grid_short : Short L.grid L.d :=
  ⟨L.exp _ L.sa,L.exp _ L.sb,L.exp _ L.sc⟩

abbrev bank := L.unitForm.words L.d L.bank_short
abbrev field := L.grid.words L.d L.grid_short

theorem step : L.bank.Step L.field :=
  repeat_step _ _ L.sd L.sc L.left_gen L.right_gen L.last_gen
    (Eventually.of_forall fun p => Nat.le_add_right (L.a p.t) (L.b p.t)) L.maps

theorem rev_step : L.bank.rev.Step L.field.rev :=
  repeat_step (P:=L.unitForm.rev) (Q:=L.grid.rev)
    ⟨L.bank_short.y,L.bank_short.x,L.bank_short.z⟩
    ⟨L.grid_short.y,L.grid_short.x,L.grid_short.z⟩ L.sd L.sc
    L.right_gen L.left_gen L.last_gen
    (Eventually.of_forall fun p => Nat.le_add_left (L.b p.t) (L.a p.t))
    (L.maps.mono fun _ h => h.rev)

end Lattice
end WLMI.Design
end

/-! # The same convolution can use either orientation -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open Weave Filter Function Finset
open scoped Classical
variable {C D : Scope} {m n d a b : ℕ → ℕ}
variable {U V W T : Band}
open Matrix
open scoped Kronecker
variable {P Q R S : Frame} {F G H L : Family}

open Nodes
variable {r : Bool} {J : Band}

abbrev facing (r : Bool) (P : Frame) := if r then P.rev else P
def sh (r : Bool) (a : ℕ → ℕ) := if r then bb a else cc a

theorem facing_box (r : Bool) (P Q : Frame) :
    family (facing r (P.box Q)) = family (facing r P) * family (facing r Q) := by
  cases r <;> rfl

theorem facing_diag (r : Bool) (U : Band) :
    family (facing r (Frame.diag U)) = family (Frame.diag U) := by
  cases r
  · rfl
  · apply same
    refine ⟨.refl _,.refl _,.refl _,Eventually.of_forall fun p i j k => ?_⟩
    change (delta j i * delta j k : p.K) = delta i j * delta i k
    by_cases h : i = j
    · subst i; rfl
    simp [delta_ne h,delta_ne (Ne.symm h)]

theorem facing_shared (r : Bool) (U : Band) (h : ∀ᶠ t in atTop, U.n t = a t) :
    family (facing r (Frame.cx U)) = sh r a := by
  cases r
  · exact cc_eq U h
  · exact bb_eq U h

theorem powers_shared (r : Bool) {k : ℕ} (hk : 1 ≤ k) :
    powers (shared r k) = sh r (fun t => k^t) := by
  cases r; exact powers_C hk; exact powers_B hk

theorem facing_long {l : ℕ} (r : Bool) (A B : Tri (Weave.R ℚ l)) :
    family (facing r (Frame.long (A.box B) (evalLocal l))) =
      many (shape (orient r A) * shape (orient r B)) := by
  cases r <;> rfl

theorem all_delta {K X : Type} [Field K] {d : ℕ} (x y : Fin d → X) :
    (∏ i, (delta (x i) (y i) : K)) = delta x y := by
  simpa only [cast_delta] using word_delta (K:=K) x y

namespace Lattice

variable (L : Lattice)

abbrev inX := L.A.word L.d L.grid_short.x
abbrev inY := L.B.word L.d L.grid_short.y
abbrev inZ := L.Z.word L.d L.grid_short.z

theorem bank_eq : family L.bank = family (Frame.diag L.inZ) := by
  apply same
  refine ⟨.refl _,.refl _,.refl _,Eventually.of_forall fun p x y z => ?_⟩
  change (∏ i : Fin (L.d p.t), delta (x i) (y i) * delta (x i) (z i) : p.K) =
    delta x y * delta x z
  rw [prod_mul_distrib,all_delta,all_delta]

theorem rev_bank : family L.bank.rev = family (Frame.diag L.inZ) := by
  have h := (family_iff.mp L.bank_eq).rev
  exact (same h).trans (facing_diag true _)

theorem transform (r : Bool) :
    Moves (dd (fun t => L.c t ^ L.d t)) (family (facing r L.field)) := by
  rw [←dd_eq L.inZ (a:=fun t => L.c t ^ L.d t) (Eventually.of_forall fun _ => rfl)]
  cases r
  · rw [←L.bank_eq]; exact L.step.apply
  · rw [←L.rev_bank]; exact L.rev_step.apply

end Lattice
end WLMI.Design
end

/-! # Amplifying a checked bilinear identity over an arbitrary field -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open Weave Filter Function Finset
open scoped Classical

open Matrix
variable {K : Type} [Field K] {x y z i j k m n d a b t H L N : ℕ}

namespace Power
variable {r s u v w M h D : ℕ}

variable {A B C : Sq K H}
  {hxy : x*y ≤ H} {hyz : y*z ≤ H} {hxz : x*z ≤ H}

def tensorPower (A : Sq K H) (d : ℕ) : Matrix (Box H d) (Box H d) K :=
  Matrix.of fun i j => ∏ k, A (i k) (j k)

def factor (h : x*y ≤ H) (A : Sq K H) (u : Box H d) (p : Flat x y d) : K :=
  tensorPower A d u (combine h p)

theorem match_digits (i j : Fin (x^d)) :
    (∏ k, (delta (digits i k) (digits j k) : K)) = delta i j := by
  rw [all_delta]
  exact delta_equiv finFunctionFinEquiv.symm i j

theorem lifted (h : IsProduct hxy hyz hxz A B C)
    (u : Flat x y d) (v : Flat y z d) (w : Flat x z d) :
    (∑ p, factor hxy A p u * factor hyz B p v * factor hxz C p w) =
      delta u.2 v.1 * delta (u.1,v.2) w := by
  simp only [factor,tensorPower,of_apply,combine,←prod_mul_distrib]
  rw [←Fintype.prod_sum (κ:=fun _ : Fin d => Fin H) (fun i r =>
      A r (insidePair hxy (digits u.1 i) (digits u.2 i)) *
      B r (insidePair hyz (digits v.1 i) (digits v.2 i)) *
      C r (insidePair hxz (digits w.1 i) (digits w.2 i)))]
  unfold IsProduct at h
  simp only [h,prod_mul_distrib,match_digits]
  rw [delta_pair,mul_assoc]

theorem lifted_rev (h : IsProduct hxy hyz hxz A B C)
    (u : Flat x z d) (v : Flat z y d) (w : Flat x y d) :
    (∑ p, factor hxz C p u * factor hyz B p (v.2,v.1) * factor hxy A p w) =
      delta u.2 v.1 * delta (u.1,v.2) w := by
  have e := lifted h w (v.2,v.1) u
  simp only [delta_pair] at e ⊢
  rw [delta_symm u.2,delta_symm u.1,delta_symm v.2]
  refine Eq.trans ?_ (e.trans (by ac_rfl))
  exact sum_congr rfl (fun _ _ => by ac_rfl)

theorem forward (h : IsProduct hxy hyz hxz A B C)
    (X : Flat x y d → K) (Y : Flat y z d → K) (w : Flat x z d) :
    ∑ p, factor hxz C p w * ((∑ i, factor hxy A p i * X i) *
      (∑ j, factor hyz B p j * Y j)) =
      ∑ j, X (w.1,j) * Y (j,w.2) := by
  rw [distribute X Y (factor hxy A) (factor hyz B) (fun p => factor hxz C p w)]
  apply Eq.trans _ (dense X Y w.1 w.2)
  simp_rw [lifted h]

theorem backward (h : IsProduct hxy hyz hxz A B C)
    (X : Flat x z d → K) (Y : Flat y z d → K) (w : Flat x y d) :
    ∑ p, factor hxy A p w * ((∑ i, factor hxz C p i * X i) *
      (∑ j, factor hyz B p j * Y j)) =
      ∑ j, X (w.1,j) * Y (w.2,j) := by
  let b := fun p (v : Flat z y d) => factor hyz B p (v.2,v.1)
  let V := fun v : Flat z y d => Y (v.2,v.1)
  have e (p : Box H d) :
      (∑ j, factor hyz B p j * Y j) = ∑ j, b p j * V j :=
    (Equiv.sum_comp (Equiv.prodComm _ _) (fun j => factor hyz B p j * Y j)).symm
  simp_rw [e]
  rw [distribute X V (factor hxz C) b (fun p => factor hxy A p w)]
  apply Eq.trans _ (dense X V w.1 w.2)
  simp only [b,lifted_rev h]

end Power
end WLMI.Design
end

/-! # Loading a pair of coordinates into the powered vector -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open Weave Filter Function Finset
open scoped Classical

open Matrix
variable {K : Type} [Field K] {x y z i j k m n d a b t H L N : ℕ}

namespace Power
variable {r s u v w M h D : ℕ}

abbrev Sheet (K : Type) := ℕ → ℕ → K
abbrev Data (K : Type) (H d : ℕ) := ℕ → Box H d → K

def readTab (X : Tab K m n) (i j : ℕ) :=
  if hi : i < m then (if hj : j < n then X ⟨i,hi⟩ ⟨j,hj⟩ else 0) else 0

@[simp] theorem tab_val (X : Tab K m n) (i : Fin m) (j : Fin n) :
    readTab X i j = X i j := by simp [readTab,i.isLt,j.isLt]

def tile (x y d : ℕ) (X : Sheet K) (i j : ℕ) (p : Flat x y d) :=
  X (p.1.val+x^d*i) (p.2.val+y^d*j)

def load (x y H d : ℕ) (X : Sheet K) (i j u : ℕ) : K :=
  if within x y H d u then X (xcoord x y H d u + x^d*i) (ycoord y H d u+y^d*j) else 0

def input (x y H d : ℕ) (X : Sheet K) (i j : ℕ → ℕ) : Data K H d :=
  fun a v => load x y H d X (i a) (j a) (code v)

def act (A : Sq K H) (V : Data K H d) : Data K H d :=
  fun i u => (tensorPower A d).mulVec (V i) u

def encoder (hxy : x*y ≤ H) (A : Sq K H) (X : Sheet K) (i j : ℕ) (u : Box H d) :=
  ∑ z, factor hxy A u z * tile x y d X i j z

theorem loaded (hxy : x*y ≤ H) (A : Sq K H) (X : Sheet K) (i j : ℕ → ℕ)
    (v : ℕ) (u : Box H d) :
    act A (input x y H d X i j) v u = encoder hxy A X (i v) (j v) u := by
  symm
  apply Fintype.sum_of_injective _ (combine_inj hxy)
  · intro z e
    have h : ¬within x y H d (code z) := fun k => e (cover hxy z k)
    simp [input,load,h]
  · intro z
    simp only [factor,tile,input,load,ite_eq_left (valid hxy z),x_read,y_read]

theorem transposed (hxy : x*y ≤ H) (A : Sq K H) (V : Data K H d)
    (i : ℕ) (z : Flat x y d) :
    act Aᵀ V i (combine hxy z) = ∑ u, factor hxy A u z * V i u := rfl

def block (x d a : ℕ) := a / x^d
def localIndex (h : 0 < x) (d a : ℕ) : Fin (x^d) :=
  ⟨a % x^d,Nat.mod_lt _ (pow_pos h _)⟩

theorem read_block (h : 0 < x) (d a : ℕ) :
    (localIndex h d a).val + x^d * block x d a = a := Nat.mod_add_div _ _

theorem block_lt (hm : m ≤ x^d*i) (j : Fin m) : block x d j < i :=
  Nat.div_lt_of_lt_mul (j.isLt.trans_le hm)

theorem high_col (Y : Tab K m n) (r : ℕ) (u : Fin n) :
    readTab Y r u = if hr : r < m then Y ⟨r,hr⟩ u else 0 := by
  simp [readTab,u.isLt]

end Power
end WLMI.Design
end
