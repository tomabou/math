import WLMI.NumberHeight.Basis
import WLMI.Circuits.Subband
import WLMI.Circuits.LocalChange
import Mathlib.LinearAlgebra.Lagrange

/-! # Matching the true and false slots by their order in each class -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open Weave Filter Function Finset
open scoped Classical

namespace EqualLayer
variable {I : Type} [Fintype I] [Nonempty I] {φ : I → Bool}
  {n : ℕ} {C : Scope} {F : Type*} [CommRing F]

def ticket (i : Slots n) := if i.1 then i.2.val else n+i.2.val

theorem distinct : Injective (@ticket n) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ e
  cases a <;> cases b <;> simp [ticket] at * <;> omega

def group (u : Labels φ n) (b : Bool) := fun i => up u i = b

theorem size (u : Labels φ n) (b : Bool) : count (Subtype (group u b)) = n := by
  have e : count (Subtype (group u b)) = ∑ i, if group u b i then 1 else 0 := by
    rw [sum_boole,Nat.cast_id]
    exact Fintype.card_subtype (group u b)
  rw [e]
  cases b
  · refine (sum_congr rfl fun i _ => ?_).trans (count_false u)
    unfold group bit; cases up u i <;> simp
  · refine (sum_congr rfl fun i _ => ?_).trans (count_true u)
    unfold group bit; cases up u i <;> simp

def seat (u : Labels φ n) (i : Slots n) : Fin n :=
  ⟨_,subrank_fin distinct _ (size u (up u i)) ⟨i,rfl⟩⟩

def perm (u : Labels φ n) : Slots n ≃ Slots n := by
  refine Equiv.ofBijective (fun i => (up u i, seat u i))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,rfl⟩)
  intro i j e
  have h : up u i = up u j := congrArg Prod.fst e
  have g : prior (group u (up u i)) ticket i = prior (group u (up u j)) ticket j :=
    congrArg (fun v : Slots n => v.2.val) e
  rw [h] at g
  have z := (subrank_equiv distinct _ (size u (up u j))).1
  exact congrArg Subtype.val (z (a₁:=⟨i,h⟩) (a₂:=⟨j,rfl⟩) (Fin.ext g))

theorem product (u : Labels φ n) (f g : Fin n → F) :
    (∏ i : Slots n, if up u i then f (seat u i) else g (seat u i)) =
      ∏ j, f j * g j := by
  have h := Equiv.prod_comp (perm u) (fun i => if i.1 then f i.2 else g i.2)
  refine h.trans ?_
  simp [Fintype.prod_prod_type,prod_mul_distrib]

end EqualLayer
end WLMI.Design
end

/-! # Reading one slot of the equal-weight labels -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open Weave Filter Function Finset
open scoped Classical

namespace EqualLayer
variable {I : Type} [Fintype I] [Nonempty I] {φ : I → Bool}
  {n : ℕ} {C : Scope} {F : Type*} [CommRing F]

abbrev chosen (φ : I → Bool) : Condition (Band.power I) :=
  fun t u => wtFlag φ u = hot φ t

theorem hot_size (φ : I → Bool) : Expo (fun t => (hot φ t).val) :=
  Expo.nat.down (Eventually.of_forall fun _ => Nat.le_of_lt_succ (hot φ _).isLt)

theorem visible (φ : I → Bool) : Observable (Band.power I) (chosen φ) := by
  intro C x hx
  let r : C.Aux := fun p _ => p.t
  let j : ∀ p, (C.each r).D p → Fin p.t := fun _ v => v.2
  have hi := Rep.digit (C:=C.each r) (U:=Band.std I) (d:=id) (h:=Expo.grow (count I))
    (i:=j) (hx.each r) Expo.nat (NatG.index r)
  have v := hi.select (X:=.nat) (fun u _ _ => bit (φ u)) (fun _ => NatG.const _)
  have f := NatG.sumFin (f:=fun p w i => bit (φ (x p w i)))
    (NatG.height (C:=C)) (Fits.cap Expo.nat) v
  exact (f.eq (NatG.slot (hot_size φ))).change fun p w =>
    show (wtFlag φ (x p w)).val = (hot φ p.t).val ↔ wtFlag φ (x p w) = hot φ p.t from
      Fin.ext_iff.symm

abbrev oneSide (φ : I → Bool) : Band := by
  let : ∀ t, Nonempty (Subtype (chosen φ t)) := bin_nonempty φ
  exact (Band.power I).cut (chosen φ)

abbrev labels (φ : I → Bool) : Band := oneSide φ ⊠ᵦ oneSide φ

theorem number_labels (φ : I → Bool) (n : ℕ) :
    (labels φ).n n = count (Labels φ n) :=
  ((labels φ).card n).symm

variable {u : C.Item (labels φ)} {i : ∀ p, C.D p → Fin p.t}

theorem access (hu : Rep C (labels φ) u) (b : Bool)
    (hi : NatG C (fun p w => (i p w).val)) :
    Rep C (.std I) (fun p w => label (u p w) (b,i p w)) := by
  let : ∀ t, Nonempty (Subtype (chosen φ t)) := bin_nonempty φ
  cases b
  · have h := hu.snd.out (visible φ)
    exact Rep.digit (C:=C) (i:=i) (d:=id) h Expo.nat hi
  · have h := hu.fst.out (visible φ)
    exact Rep.digit (C:=C) (i:=i) (d:=id) h Expo.nat hi

theorem face_test (hu : Rep C (labels φ) u) (b : Bool)
    (hi : NatG C (fun p w => (i p w).val)) :
    Test C (fun p w => up (u p w) (b,i p w) = true) :=
  (access (i:=i) hu b hi).test fun x => face φ b x = true

theorem ticket_gen (b : Bool) (hi : NatG C (fun p w => (i p w).val)) :
    NatG C (fun p w => ticket (b,i p w)) := by
  cases b; exact NatG.height.add hi; exact hi

end EqualLayer
end WLMI.Design
end

/-! # Uniformly placing a pair of words in the selected slots -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open Weave Filter Function Finset
open scoped Classical

namespace EqualLayer
variable {I : Type} [Fintype I] [Nonempty I] {φ : I → Bool}
  {n : ℕ} {C : Scope} {F : Type*} [CommRing F]

variable {u : C.Item (labels φ)} {i : ∀ p, C.D p → Fin p.t}

def contribution (u : Labels φ n) (s j : Slots n) :=
  if group u (up u s) j then (if ticket j < ticket s then 1 else 0) else 0

theorem count_at (u : Labels φ n) (s : Slots n) :
    (seat u s).val = (∑ j, contribution u s (true,j)) +
      ∑ j, contribution u s (false,j) := by
  change prior (group u (up u s)) ticket s = _
  simp only [prior,contribution,Fintype.sum_prod_type,Fintype.sum_bool]

theorem count_side (hu : Rep C (labels φ) u) (b c : Bool)
    (hi : NatG C (fun p w => (i p w).val)) :
    NatG C (fun p w => ∑ j, contribution (u p w) (b,i p w) (c,j)) := by
  let r : C.Aux := fun p _ => p.t
  let j : ∀ p, (C.each r).D p → Fin p.t := fun _ v => v.2
  have e := face_test (C:=C.each r) (i:=j) (hu.each r) c (NatG.index r)
  have d := (face_test (i:=i) hu b hi).each r
  have t := ticket_gen (C:=C.each r) (i:=j) c (NatG.index r)
  have s := Gen.each (ticket_gen (i:=i) b hi) r
  unfold contribution
  refine NatG.sumFin NatG.height (Fits.cap Expo.nat) ?_
  exact Gen.classicalIf ((e.iff d).change fun _ _ => Bool.eq_iff_iff.symm)
    (Gen.ite (t.lt s) (NatG.const 1) (NatG.const 0)) (NatG.const 0)

theorem seat_gen (hu : Rep C (labels φ) u) (b : Bool)
    (hi : NatG C (fun p w => (i p w).val)) :
    NatG C (fun p w => (seat (u p w) (b,i p w)).val) :=
  ((count_side (i:=i) hu b true hi).add (count_side (i:=i) hu b false hi)).change
    fun _ _ => (count_at ..).symm

variable {X Y Z : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    [Fintype Z] [Nonempty Z]

def place (a : I → X → Y) (b : I → X → Z)
    (u : Labels φ n) (x : Fin n → X) : Fin n → Y × Z :=
  fun j => (a (label u (true,j)) (x (seat u (true,j))),
            b (label u (false,j)) (x (seat u (false,j))))

theorem place_gen (a : I → X → Y) (b : I → X → Z) (hu : Rep C (labels φ) u)
    {x : C.Item (Band.power X)} (hx : Rep C (Band.power X) x) :
    Rep C (Band.power (Y×Z)) (fun p w => place a b (u p w) (x p w)) := by
  let r : C.Aux := fun p _ => p.t
  let j : ∀ p, (C.each r).D p → Fin p.t := fun _ v => v.2
  have h (v : Bool) : Rep (C.each r) (.std (I × X))
      (fun p w => (label (u p w.1) (v,w.2),x p w.1 (seat (u p w.1) (v,w.2)))) := by
    refine (access (i:=j) (hu.each r) v (NatG.index r)).link ?_
    exact Rep.digit (C:=C.each r) (d:=id) (h:=Expo.grow (count X))
      (i:=fun p w => seat (u p w.1) (v,w.2)) (hx.each r) Expo.nat
      (seat_gen (i:=j) (hu.each r) v (NatG.index r))
  exact Rep.word Expo.nat (((h true).map (uncurry a)).link ((h false).map (uncurry b)))

end EqualLayer
end WLMI.Design
end

/-! # Diagonal values and off-diagonal zeros of the generated placements -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open Weave Filter Function Finset
open scoped Classical

namespace EqualLayer
variable {I : Type} [Fintype I] [Nonempty I] {φ : I → Bool}
  {n : ℕ} {C : Scope} {F : Type*} [CommRing F]
variable {S : Bool → Tri F} {P Q : Tri F}
  (s : Stair S P Q φ)

def pickX (P Q : Tri F) (b : Bool) (x : P.X × Q.X) : (which P Q b).X := by
  cases b
  · exact x.2
  · exact x.1

def useX (b : Bool) (i : I) (x : P.X × Q.X) : (S b).X :=
  s.x b i (pickX P Q (face φ b i) x)

abbrev routeX (u : Labels φ n) := place (useX s true) (useX s false) u

def pickY (P Q : Tri F) (b : Bool) (x : P.Y × Q.Y) : (which P Q b).Y := by
  cases b
  · exact x.2
  · exact x.1

def useY (b : Bool) (i : I) (x : P.Y × Q.Y) : (S b).Y :=
  s.y b i (pickY P Q (face φ b i) x)

abbrev routeY (u : Labels φ n) := place (useY s true) (useY s false) u

def pickZ (P Q : Tri F) (b : Bool) (x : P.Z × Q.Z) : (which P Q b).Z := by
  cases b
  · exact x.2
  · exact x.1

def useZ (b : Bool) (i : I) (x : P.Z × Q.Z) : (S b).Z :=
  s.z b i (pickZ P Q (face φ b i) x)

abbrev routeZ (u : Labels φ n) := place (useZ s true) (useZ s false) u

theorem diag (b : Bool) (i : I) (x : P.X × Q.X) (y : P.Y × Q.Y) (z : P.Z × Q.Z) :
    (S b).val (useX s b i x) (useY s b i y) (useZ s b i z) =
    if face φ b i then P.val x.1 y.1 z.1 else Q.val x.2 y.2 z.2 := by
  unfold useX useY useZ
  rw [s.diag]
  generalize face φ b i = a
  cases a <;> rfl

abbrev top (S : Bool → Tri F) := (S true).box (S false)

theorem slots (v : Bool → Fin n → F) :
    (∏ i, v true i * v false i) = ∏ i : Slots n, v i.1 i.2 := by
  simp [Fintype.prod_prod_type,prod_mul_distrib]

theorem center (u : Labels φ n)
    (x : Fin n → P.X × Q.X) (y : Fin n → P.Y × Q.Y) (z : Fin n → P.Z × Q.Z) :
    (∏ i, (top S).val (routeX s u x i) (routeY s u y i) (routeZ s u z i)) =
    ∏ i, (P.box Q).val (x i) (y i) (z i) := by
  let v := fun (b : Bool) (i : Fin n) =>
    (S b).val (useX s b (label u (b,i)) (x (seat u (b,i))))
      (useY s b (label u (b,i)) (y (seat u (b,i))))
      (useZ s b (label u (b,i)) (z (seat u (b,i))))
  apply (slots v).trans
  refine Eq.trans ?_ (product u (fun i => P.val (x i).1 (y i).1 (z i).1)
    (fun i => Q.val (x i).2 (y i).2 (z i).2))
  exact prod_congr rfl fun i _ => diag s i.1 (label u i) (x (seat u i)) (y (seat u i)) (z (seat u i))

theorem outside (u v : Labels φ n) (h : u ≠ v)
    (x : Fin n → (top S).X) (y : Fin n → P.Y × Q.Y) (z : Fin n → P.Z × Q.Z) :
    (∏ i, (top S).val (x i) (routeY s u y i) (routeZ s v z i)) = 0 := by
  by_contra hn
  apply h
  symm
  apply same_class
  rintro ⟨b,i⟩ he
  let a : (S b).X := (match b with | true => (x i).1 | false => (x i).2)
  refine s.upper b (label u (b,i)) (label v (b,i)) a
    (pickY P Q _ (y (seat u (b,i)))) (pickZ P Q _ (z (seat v (b,i)))) (Ne.symm he) ?_
  intro hz
  apply hn
  refine prod_eq_zero (mem_univ i) ?_
  change (S true).val (x i).1 (routeY s u y i).1 (routeZ s v z i).1 *
    (S false).val (x i).2 (routeY s u y i).2 (routeZ s v z i).2 = 0
  cases b
  · exact mul_eq_zero_of_right _ hz
  · exact mul_eq_zero_of_left hz _

end EqualLayer
end WLMI.Design
end

/-! # A family of separated sectors with executable address maps -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open Weave Filter Function Finset
open scoped Classical
variable {C D : Scope} {m n d a b : ℕ → ℕ}
variable {U V W T : Band}

structure Region (J : Band) (S T : Frame) where
  x : Route (J ⊠ᵦ T.X) S.X
  y : Route (J ⊠ᵦ T.Y) S.Y
  z : Route (J ⊠ᵦ T.Z) S.Z
  gx : Regular _ _ x
  gy : Regular _ _ y
  gz : Regular _ _ z
  diag : ∀ᶠ p in stages, ∀ i u v w,
    S.val p (x p.t (i,u)) (y p.t (i,v)) (z p.t (i,w)) = T.val p u v w
  off : ∀ᶠ p in stages, ∀ i j, i ≠ j →
    ∀ a v w, S.val p a (y p.t (i,v)) (z p.t (j,w)) = 0

namespace EqualLayer
variable {I : Type} [Fintype I] [Nonempty I] {φ : I → Bool} {l : ℕ}
  {S : Bool → Tri (Weave.R ℚ l)} {P Q : Tri (Weave.R ℚ l)}
  (s : Stair S P Q φ)

def placement (s : Stair S P Q φ) : Region (labels φ) (Frame.long (top S) (evalLocal l))
    (Frame.long (P.box Q) (evalLocal l)) := by
  refine ⟨fun _ w => routeX s w.1 w.2,fun _ w => routeY s w.1 w.2,fun _ w => routeZ s w.1 w.2,
    fun h => place_gen _ _ h.fst h.snd,fun h => place_gen _ _ h.fst h.snd,
    fun h => place_gen _ _ h.fst h.snd,?_,?_⟩
  · filter_upwards [eventually_height (eventually_ge_atTop l)] with p h
    intro i u v w
    have e := congrFun (center s i u v w) (p.take h)
    simp only [Finset.prod_apply] at e
    change (∏ r : Fin p.t, evalLocal l p
      ((top S).val (routeX s i u r) (routeY s i v r) (routeZ s i w r))) =
      ∏ r : Fin p.t, evalLocal l p ((P.box Q).val (u r) (v r) (w r))
    simp only [local_eq h]
    exact e
  · filter_upwards [eventually_height (eventually_ge_atTop l)] with p h
    intro i j he a v w
    have e := congrFun (outside s i j he a v w) (p.take h)
    simp only [Finset.prod_apply,Pi.zero_apply] at e
    change (∏ r : Fin p.t, evalLocal l p
      ((top S).val (a r) (routeY s i v r) (routeZ s j w r))) = 0
    simp only [local_eq h]
    exact e

end EqualLayer
end WLMI.Design
end

/-! # Lagrange coefficient recovery from distinct nodes -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open Weave Filter Function Finset
open scoped Classical

namespace Nodes
open Polynomial
variable {K : Type} [Field K] {n m i j k : ℕ}

def partialBasis (v : ℕ → K) (i m : ℕ) :=
  ∏ j ∈ range m, if j = i then 1 else Lagrange.basisDivisor (v i) (v j)

theorem basis_eq (v : ℕ → K) (i : Fin n) :
    partialBasis v i.val n = Lagrange.basis univ (fun j : Fin n => v j.val) i := by
  unfold partialBasis Lagrange.basis
  rw [← Fin.prod_univ_eq_prod_range,←prod_erase_mul _ _ (mem_univ i)]
  simp only [ite_true,mul_one]
  apply prod_congr rfl
  intro j hj
  exact ite_eq_right (mt Fin.ext (mem_erase.mp hj).1)

theorem isolate (v : ℕ → K) (h : Injective (fun i : Fin n => v i.val)) (k : ℕ) (hj : j < n) :
    ∑ i : Fin n, (partialBasis v i.val n).coeff k * (v i.val)^j = delta k j := by
  have e := Lagrange.eq_interpolate (f:=X^j) (s:=univ) h.injOn (by
    rw [degree_X_pow,card_univ,Fintype.card_fin]; exact_mod_cast hj)
  rw [Lagrange.interpolate_apply] at e
  have u := congrArg (fun p : K[X] => p.coeff k) e
  simp only [coeff_X_pow,finsetSum_coeff,coeff_C_mul,eval_pow,eval_X] at u
  simp only [basis_eq]
  refine Eq.trans (sum_congr rfl fun _ _ => mul_comm _ _) ?_
  exact u.symm.trans (by simp [delta])

theorem start (v : ℕ → K) (i k : ℕ) :
    (partialBasis v i 0).coeff k = if k=0 then 1 else 0 := by
  simp [partialBasis,coeff_one]

theorem update (v : ℕ → K) (i m k : ℕ) :
    (partialBasis v i (m+1)).coeff k =
      if m=i then (partialBasis v i m).coeff k
      else (v i - v m)⁻¹ * ((if k=0 then 0 else (partialBasis v i m).coeff (k-1)) -
        (partialBasis v i m).coeff k * v m) := by
  let p := partialBasis v i m
  have e : partialBasis v i (m+1) =
      p*(if m=i then 1 else Lagrange.basisDivisor (v i) (v m)) :=
    prod_range_succ _ _
  rw [e]
  split
  · rw [mul_one]
  unfold Lagrange.basisDivisor
  rw [mul_left_comm,coeff_C_mul,mul_sub,coeff_sub,coeff_mul_C]
  cases k
  · simp [p]
  · simp [p]

end Nodes
end WLMI.Design
end

/-! # The interpolation nodes are actual, separately charged subset sums -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open Weave Filter Function Finset
open scoped Classical
variable {X Y Z : Ty} {C D : Scope}

open WLMI.Flag WLMI.Model
namespace Nodes
variable {n d : ℕ → ℕ} {i j k : C.Aux}

def tone (p : Stage) (j : ℕ) :=
  letter p.letters.val ((Band.power Bool).modulo p.t j)

theorem words (t : ℕ) : (Band.power Bool).n t = 2^t := by
  change count Bool ^ t = _
  simp [count]

theorem distinct (hn : Poly n) :
    ∀ᶠ p in stages, Injective (fun i : Fin (n p.t) => tone p i.val) := by
  filter_upwards [eventually_height (hn.tiny 1)] with p h
  rw [pow_one,←words] at h
  intro i j e
  have g := congrArg (fun x => ((Band.power Bool).num p.t x).val) (p.letters.property e)
  simp only [Band.modulo,Equiv.apply_symm_apply,Nat.mod_eq_of_lt (i.isLt.trans_le h),
    Nat.mod_eq_of_lt (j.isLt.trans_le h)] at g
  exact Fin.ext g

theorem input (j : ∀ p, C.D p → Fin p.t)
    (hj : NatG C (fun p w => (j p w).val)) : KG C (fun p w => p.letters.val (j p w)) := by
  refine (Gen.alphabet.cell hj).congr ?_
  filter_upwards [space Expo.nat] with p h
  intro w
  simp [Stage.seed,addr,(j p w).isLt.trans h,(j p w).isLt]

theorem generate (hi : NatG C i) : KG C (fun p w => tone p (i p w)) := by
  let r : C.Aux := fun p _ => p.t
  let j : ∀ p, (C.each r).D p → Fin p.t := fun _ v => v.2
  have z := (Band.power Bool).load hi
  have g := Rep.digit (C:=C.each r) (U:=Band.std Bool) (d:=id) (h:=Expo.grow (count Bool))
    (i:=j) (z.each r) Expo.nat (NatG.index r)
  simp only [tone,letter,sumRange_eq]
  exact KG.sumFin NatG.height (Fits.cap Expo.nat)
    (Gen.ite (g.test (· = true)) (input j (NatG.index r)) KG.zero)

def coefficient (n : ℕ → ℕ) (p : Stage) (k i : ℕ) :=
  (partialBasis (tone p) i (n p.t)).coeff k

theorem exact_row (hn : Poly n) :
    ∀ᶠ p in stages, ∀ k j : ℕ, j < n p.t →
      ∑ i : Fin (n p.t), coefficient n p k i * (tone p i)^j = delta k j :=
  (distinct hn).mono fun _p h k _ hj => isolate _ h k hj

end Nodes
end WLMI.Design
end

/-! # Dynamic programming for Lagrange coefficients -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open Weave Filter Function Finset
open scoped Classical
variable {X Y Z : Ty} {C D : Scope}

open WLMI.Flag WLMI.Model
namespace Nodes
variable {n d : ℕ → ℕ} {i j k : C.Aux}

def row (p : Stage) (i j : ℕ) : Fin p.N → p.K :=
  fun k => (partialBasis (tone p) i j).coeff k.val

theorem row_read (ha : Gen C (.tab .field) (fun p w => row p (i p w) (j p w)))
    (hk : NatG C k) (he : ∀ᶠ p in stages, ∀ w, k p w < p.N) :
    KG C (fun p w => (partialBasis (tone p) (i p w) (j p w)).coeff (k p w)) := by
  refine (ha.cell hk).congr ?_
  filter_upwards [he] with p h
  intro w; simp [row,addr,h w]

theorem advance (hi : NatG C i) (hj : NatG C j)
    (ha : Gen C (.tab .field) (fun p w => row p (i p w) (j p w))) :
    Gen C (.tab .field) (fun p w => row p (i p w) (j p w+1)) := by
  let r : C.Aux := fun p _ => p.N
  have hk := NatG.index r
  have s := row_read (ha.each r) hk (Eventually.of_forall fun _ u => u.2.isLt)
  have g := row_read (ha.each r) (hk.sub (NatG.const 1))
    (Eventually.of_forall fun _ u => (Nat.sub_le _ _).trans_lt u.2.isLt)
  have v := Gen.each (generate hi) r
  have w := Gen.each (generate hj) r
  have r₀ := Gen.ite (hk.eq (NatG.const 0)) KG.zero g
  have d := KG.mul (KG.inv (KG.sub v w)) (KG.sub r₀ (KG.mul s w))
  apply Gen.table
  refine (Gen.ite ((hj.eq hi).each r) s d).change fun _ _ => ?_
  exact (update ..).symm

theorem provide (hn : Expo n) (hi : NatG C i) :
    Gen C (.tab .field) (fun p w => row p (i p w) (n p.t)) := by
  let f : C.Trace (.tab .field) := fun p w m => row p (i p w) m
  let r : C.Aux := fun p _ => n p.t
  refine Gen.linear f (NatG.slot hn) (Fits.cap hn) ?_ ?_
  · apply Gen.table
    refine (Gen.ite ((NatG.index (C:=C) (fun p _ => p.N)).eq (NatG.const 0))
      KG.one KG.zero).change fun p w => ?_
    exact (start ..).symm
  · have z := NatG.index r
    have w := Gen.each hi r
    obtain ⟨a,ca,ha⟩ := Gen.pair (z.eq w) (Gen.pair (generate w) (generate z))
    refine ⟨NumberHeight.Basis.update a,NumberHeight.Basis.control ca,
      NumberHeight.Basis.linear ca.tame,?_⟩
    filter_upwards [ha] with p h
    intro x
    change (NumberHeight.Basis.update a).eval p.pos p.seed (Expr.assign p.N p.t)
      (C.val p x.1,x.2.val,f p x.1 x.2.val) = _
    rw [NumberHeight.Basis.formula]
    change NumberHeight.Basis.next (a.on p ((C.each r).val p x)) _ = _
    rw [h]
    funext k
    simp only [NumberHeight.Basis.next,decide_eq_true_eq]
    exact (update (tone p) (i p x.1) x.2.val k.val).symm

theorem get (hn : Expo n) (hk : NatG C k) (hi : NatG C i)
    (he : ∀ᶠ p in stages, ∀ w, k p w < n p.t) :
    KG C (fun p w => coefficient n p (k p w) (i p w)) :=
  row_read (provide hn hi) hk ((he.and (space hn)).mono fun _ h w => (h.1 w).trans h.2)

end Nodes
end WLMI.Design
end
