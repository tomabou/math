import WeightedEdmonds.Local.Parametrization
import WeightedEdmonds.Valuation.Inheritance

/-!
# A single frame slope gives a constant pivot set

At the pivot degree, the factors depending on the scale cancel
exactly in the lift. At all other degrees the coefficient is zero
in the residue by strict interior optimality.
-/

noncomputable section
namespace Weighted.Gauss

open MvPolynomial Module

variable {K Γ k U I J E Ω : Type} [Field K] [Field k] [Field E] [Field Ω]
    [Algebra k E] [Algebra E Ω] [LinearOrderedCommGroupWithZero Γ] {u : Valuation K Γ}
    {s t : K}

theorem Data.coeff_same (r : Data u k) {η θ : I → MvPolynomial U K}
    (p : (r.test η).integer) (q : (r.test θ).integer) (d : U →₀ ℕ)
    (he : coeff d (aeval η p.val) = coeff d (aeval θ q.val)) :
    coeff d (r.residue η p) = coeff d (r.residue θ q) := by
  rw [← r.form_spec,← r.form_spec,inc,coeff_map,coeff_map] at he
  rw [residue,residue,RingHom.comp_apply,RingHom.comp_apply,coeff_map,coeff_map]
  exact congrArg r.red (u.integer.subtype_injective he)

namespace Window

variable {B : ℕ} [Fintype J] [DecidableEq J] {b : Basis J K (restrictTotalDegree I K B)}
    {Y : I → MvPolynomial U K} (w : Window u b Y s)

theorem at_pivot (i : J) (d : U ⊕ I →₀ ℕ) (hd : amount flag d = amount flag (w.col i)) :
    coeff d (aeval (noisy Y s) (frame b Y w.col s i).val) =
      coeff d (aeval (noisy Y 1) (frame b Y w.col 1 i).val) := by
  rw [frame_scale b Y w.col w.ne (w.win.base w.ne),Submodule.coe_smul_of_tower,map_smul,
    coeff_smul,smul_eq_mul,noisy_coeff Y s,hd,mul_comm (coeff _ _),
    inv_mul_cancel_left₀ (pow_ne_zero _ w.ne)]

theorem pure_self (r : Data u k) (i : J) :
    Pure (r.residue (noisy Y s) (w.self.tests r i)) (amount flag (w.col i)) :=
  r.row_pure w.pos w.lt w.gt w.winLeft w.winRight w.self.left w.self.right
    w.ne w.win w.self.forward i

theorem same_rows (w' : Window u b Y t) (r : Data u k) (he : w.col = w'.col)
    (i : J) :
    r.residue (noisy Y s) (w.self.tests r i) = r.residue (noisy Y t) (w'.self.tests r i) := by
  ext d
  by_cases hd : amount flag d = amount flag (w.col i)
  · apply r.coeff_same
    change coeff d (aeval (noisy Y s) (frame b Y w.col s i).val) =
      coeff d (aeval (noisy Y t) (frame b Y w'.col t i).val)
    rw [w.at_pivot i d hd,w'.at_pivot i d (he ▸ hd),he]
  · have h₁ := mt (w.pure_self r i d) hd
    have h₂ := mt (w'.pure_self r i d) (by rw [← he]; exact hd)
    rw [not_not.mp h₁, not_not.mp h₂]

theorem fixed (w' : Window u b Y t) (r : Data u k) (y : U → E)
    (he : slope w.col = slope w'.col) :
    w.self.plane r y Ω = w'.self.plane r y Ω := by
  let w₂ := w.replace w' he
  have hrow : w.self.polys r y = w₂.self.polys r y :=
    funext fun i ↦ congrArg (slice (algebraMap k E) y) (w.same_rows w₂ r rfl i)
  rw [← w₂.self.canonical w'.self r y]
  ext v
  change Weighted.Hasse.Same (Set.range (w.self.polys r y)) v 0 ↔
    Weighted.Hasse.Same (Set.range (w₂.self.polys r y)) v 0
  rw [hrow]

end Window
end Weighted.Gauss

end

/-!
# Joining the three groups before taking derivatives
-/

noncomputable section
namespace Weighted.Gauss

open MvPolynomial Set

variable {I U K Γ k E : Type} [Field K] [Field k] [Field E] [Algebra k E]
    [LinearOrderedCommGroupWithZero Γ] {u : Valuation K Γ}
    {r : Data u k} {Y : I → MvPolynomial U K} {s : K} {y : U → E} {B : ℕ}

theorem Derived.mono {S T : Set (MvPolynomial I K)} {p : MvPolynomial I K}
    (h : Derived s S p) (hl : S ⊆ T) : Derived s T p := by
  induction h with
  | basic _ hp => exact .basic _ (hl hp)
  | zero => exact .zero
  | step _ _ d ih => exact .step _ ih d

namespace Kept

variable (A C : Kept r Y s y B)

def join : Kept r Y s y B where
  base := A.base ∪ C.base
  finite := A.finite.union C.finite
  degree _ h := h.elim (A.degree _) (C.degree _)
  hom _ h := h.elim (A.hom _) (C.hom _)

theorem mono (h : A.base ⊆ C.base) : range A.polys ⊆ range C.polys := by
  rintro _ ⟨j,rfl⟩
  exact ⟨⟨_,Derived.mono j.property h⟩,rfl⟩

theorem join_left : range A.polys ⊆ range (A.join C).polys :=
  A.mono _ subset_union_left

theorem join_right : range C.polys ⊆ range (A.join C).polys :=
  C.mono _ subset_union_right

theorem join_bound {W : Valuation (MvPolynomial I K) Γ}
    (ha : ∀ p ∈ A.base, W p ≤ 1) (hc : ∀ p ∈ C.base, W p ≤ 1) :
    ∀ p ∈ (A.join C).base, W p ≤ 1 :=
  fun p h ↦ h.elim (ha p) (hc p)

end Kept
end Weighted.Gauss

end

/-!
# A polynomial cap for the rank of representative motions

The bound is valid even when it exceeds the dimension of the table.
This avoids a separate case in the universal counting condition.
-/

noncomputable section
set_option autoImplicit false

namespace Weighted.Capacity

open MvPolynomial

def response (d t : ℕ) := 1+t*d

def orbit (d t : ℕ) := (3+t*d)^8

theorem choose_upper (a b : ℕ) : a.choose b ≤ a^b := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  exact (Nat.div_le_self _ _).trans (Nat.descFactorial_le_pow _ _)

theorem input_power (p b a : ℕ) (h : 3 ≤ a) (hle : p + b ≤ a^2) : p+b*(a^8+1) ≤ a^11 := by
  have ha : 1 ≤ a := by omega
  have h₂ : 1 ≤ a^8 := Nat.one_le_pow _ _ ha
  have hn : p+b*(a^8+1) ≤ a^11 := by
    calc
      _ ≤ (p+b)*(a^8+1) := by
        rw [add_mul]
        exact Nat.add_le_add (Nat.le_mul_of_pos_right p (Nat.succ_pos _)) le_rfl
      _ ≤ a^2 * (a^8*a) := Nat.mul_le_mul hle (by
        have ht := Nat.mul_le_mul_left (a^8) (show 2 ≤ a by omega)
        omega)
      _ = _ := by ring
  exact hn

theorem exponent_power (a : ℕ) (h : 3 ≤ a) : 11*a^3 < a^8+1 := by
  have h₄ : 11*a^3 < a^8+1 := by
    have hl : 11 ≤ a^5 := le_trans (show 11 ≤ (3:ℕ)^5 by decide) (Nat.pow_le_pow_left h _)
    exact Nat.lt_add_one_of_le ((Nat.mul_le_mul_right (a^3) hl).trans_eq (by ring))
  exact h₄

theorem count_aux (p b a : ℕ) (h : 3 ≤ a) (hle : p + b ≤ a^2) :
    (p+b*(a^8+1)).choose (b*(a^8+1)) < 2^(a^8+1) := by
  have ha : 1 ≤ a := by omega
  have hn := input_power p b a h hle
  have h₄ := exponent_power a h
  rw [← Nat.choose_symm_add]
  apply (choose_upper _ _).trans_lt
  calc
    _ ≤ (a^11)^p := Nat.pow_le_pow_left hn _
    _ ≤ ((2^a)^11)^(a^2) := by
      exact le_trans (Nat.pow_le_pow_right (show 1 ≤ a^11 from Nat.one_le_pow _ _ ha) ((Nat.le_add_right p b).trans hle))
        (Nat.pow_le_pow_left (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _) _)
    _ = 2^(11*a^3) := by rw [← Nat.pow_mul,← Nat.pow_mul];congr 1;ring
    _ < _ := Nat.pow_lt_pow_right (by decide) h₄

theorem count (d t : ℕ) :
    (Fintype.card (WSlope.Param.Coord t d) + response d t * (orbit d t + 1)).choose
      (response d t * (orbit d t + 1)) < 2 ^ (orbit d t + 1) := by
  simp only [WSlope.Param.Coord,Fintype.card_option,Fintype.card_prod,
    WSlope.Param.Slot,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  apply count_aux _ _ (3+t*d) (by omega)
  unfold response
  rw [pow_two,add_mul,mul_add,mul_add]
  omega

end Weighted.Capacity

end

/-!
# A uniform bound on the derivative list

Encode a nonzero derived test by a source and at most B derivatives.
Zero orders pad a short code. Each exponent is bounded in the degree
box, even when different starting polynomials have the same derivative.
-/

noncomputable section

namespace Weighted.Gauss.Derived

open MvPolynomial Set WeightedCube.Jet WeightedCube.Passage

variable {K I : Type} [Field K] {A : Set (MvPolynomial I K)} {s : K}
    {p : MvPolynomial I K} {B : ℕ}

abbrev Digit (I : Type) (B : ℕ) := {a : I →₀ ℕ // ∀ i, a i ≤ B}

def emptyDigit (I : Type) (B : ℕ) : Digit I B := ⟨0, fun _ ↦ Nat.zero_le _⟩

def applyCode (s : K) (p : MvPolynomial I K) : (n : ℕ) → (Fin n → Digit I B) → MvPolynomial I K
  | 0, _ => p
  | n+1, w => coeff (w 0).val (taylor s (applyCode s p n (Fin.tail w)))

theorem same (s : K) (p : MvPolynomial I K) (n : ℕ) :
    applyCode s p n (fun _ ↦ emptyDigit I B) = p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change coeff 0 (taylor s (applyCode s p n (fun _ ↦ emptyDigit I B))) = _
    rw [taylor_constant,ih]

theorem by_code (h : Derived s A p) (hd : ∀ f ∈ A, f.totalDegree ≤ B)
    (n : ℕ) (hn : B ≤ p.totalDegree+n) :
    ∃ f ∈ insert 0 A, ∃ w : Fin n → Digit I B, applyCode s f n w = p := by
  classical
  induction n generalizing p with
  | zero =>
    have hm : p ∈ insert 0 A := by
      by_contra hh
      rw [mem_insert_iff,not_or] at hh
      obtain ⟨g,hg,hl,_⟩ := h.previous hh.2 hh.1
      have := hg.degree hd
      omega
    exact ⟨p,hm,_,same _ _ _⟩
  | succ n ih =>
    by_cases hh : p ∈ insert 0 A
    · exact ⟨p,hh,_,same _ _ _⟩
    rw [mem_insert_iff,not_or] at hh
    obtain ⟨g,hg,hl,d,hmem,he⟩ := h.previous hh.2 hh.1
    obtain ⟨f,hf,w,hw⟩ := ih hg (by omega)
    have ht := (taylor_joint s g d (mem_support_iff.mp hmem)).trans (hg.degree hd)
    have hb : ∀ i, d i ≤ B := by
      intro i
      by_cases hz : d i = 0
      · simp [hz]
      have hle : d i ≤ size d := Finset.single_le_sum (fun j _ ↦ Nat.zero_le (d j))
        (Finsupp.mem_support_iff.mpr hz)
      omega
    exact ⟨f,hf,Fin.cons (⟨d,hb⟩ : Digit I B) w,by
      rw [applyCode,Fin.cons_zero,Fin.tail_cons,hw,he]⟩

def cap (r B t : ℕ) := (t+1) * ((B+1)^r)^B

theorem bound [Fintype I] (s : K) (ha : A.Finite) (hd : ∀ f ∈ A, f.totalDegree ≤ B) :
    {f | Derived s A f}.ncard ≤ cap (Fintype.card I) B A.ncard := by
  classical
  letI := (ha.insert 0).fintype
  let e : Digit I B ≃ (I → Fin (B+1)) := Weighted.Count.boxEquiv I B
  letI := Fintype.ofEquiv _ e.symm
  let L := (↥(insert 0 A)) × (Fin B → Digit I B)
  let code (p : L) := applyCode s p.1.val B p.2
  have hs : {f | Derived s A f} ⊆ range code := by
    intro f hf
    obtain ⟨g,hg,w,hw⟩ := by_code hf hd B (Nat.le_add_left ..)
    exact ⟨(⟨g,hg⟩,w),hw⟩
  letI := (finite_range code).fintype
  have hsize : (range code).ncard ≤ Nat.card L := by
    rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
    exact Fintype.card_range_le code
  have he := (Set.ncard_le_ncard hs (finite_range _)).trans hsize
  apply he.trans
  rw [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_congr e,Fintype.card_fun,Fintype.card_fin]
  apply Nat.mul_le_mul_right
  rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
  exact Set.ncard_insert_le _ _

end Weighted.Gauss.Derived

end

/-!
# Explicit growth of the cardinalities in the selection argument

A single step is chosen without knowing the number of steps or the
mesh. The same choice works at every smaller target degree.
-/

noncomputable section
set_option autoImplicit false

namespace Weighted.Capacity

def base (d j B : ℕ) := 16+d+d*j+B+j
def nextSize (d j B : ℕ) := 2^(base d j B * base d j B)

theorem gap (a : ℕ) (h : 16 ≤ a) : 28 * a^4 < 2^(a*a) := by
  calc
    _ ≤ 2^5 * (2^a)^4 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
    _ = 2^(5+a*4) := by rw [Nat.pow_add,Nat.pow_mul]
    _ < 2^(a*a) := Nat.pow_lt_pow_right (by decide) (by
      have ht := Nat.mul_le_mul_right a h
      omega)

theorem overhead (a j D B : ℕ) (h : 16 ≤ a) (hj : j ≤ a) (hd : D ≤ a) (hb : B ≤ a) :
    a*a*((25*D+2)*B) + j < 2^(a*a) := by
  have ht : a ≤ a^4 := (pow_one a).symm.le.trans
    (Nat.pow_le_pow_right (by omega : 0 < a) (by decide))
  calc
    _ ≤ a*a*((27*a)*a) + a^4 := Nat.add_le_add (Nat.mul_le_mul_left _
      (Nat.mul_le_mul (by omega) hb)) (hj.trans ht)
    _ = 28*a^4 := by ring
    _ < _ := gap a h

theorem more (d j B : ℕ) : j+j < nextSize d j B := by
  let a := base d j B
  have h : 16 ≤ a := by unfold a base;omega
  have hj : j ≤ a := Nat.le_add_left _ _
  have ht : a ≤ a^4 := (pow_one a).symm.le.trans
    (Nat.pow_le_pow_right (by omega : 0 < a) (by decide))
  exact lt_of_le_of_lt (by omega : j+j ≤ 28*a^4) (gap a h)

theorem orbit_le {d k : ℕ} (hk : 3 ≤ k) (hd : d ≤ k) : orbit d k ≤ k^24 := by
  have h₂ : k ≤ k*k := Nat.le_mul_of_pos_right k (by omega)
  have h₃ := Nat.mul_le_mul_left (k*k) hk
  have h₄ := Nat.mul_le_mul_left k hd
  have h : 3+k*d ≤ k^3 := by
    rw [pow_succ,pow_two]
    omega
  rw [orbit]
  exact (Nat.pow_le_pow_left h 8).trans_eq (by rw [← Nat.pow_mul])

theorem width {d k D : ℕ} (hk : 3 ≤ k) (hd : d ≤ k) (hD : D ≤ k) :
    2 + (orbit d k + D).choose D ≤ k^(25*D+2) := by
  have hu : k ≤ k^24 := (pow_one k).symm.le.trans
    (Nat.pow_le_pow_right (by omega : 0 < k) (by decide))
  have ht := Nat.mul_le_mul_left (k^24) hk
  have hc : orbit d k + D ≤ k^25 := by
    have hz := orbit_le hk hd
    rw [pow_succ]
    omega
  have hle : (orbit d k + D).choose D ≤ k^(25*D) := by
    apply (choose_upper _ _).trans
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left hc _
  rw [Nat.pow_add]
  have hm := Nat.mul_le_mul_left (k^(25*D))
    (show 3 ≤ k^2 by exact le_trans (show 3 ≤ (3:ℕ)^2 by decide) (Nat.pow_le_pow_left hk _))
  have hp : 0 < k^(25*D) := pow_pos (by omega) _
  omega

theorem fits (d j B b : ℕ) (hb : b ≤ B) :
    (2 + (orbit d (nextSize d j B) + d*j).choose (d*j))^b <
      2^(nextSize d j B - j) := by
  let a := base d j B
  let k := 2^(a*a)
  have hab : 16 ≤ a ∧ j ≤ a ∧ d ≤ a ∧ d*j ≤ a ∧ B ≤ a := by
    unfold a base;omega
  obtain ⟨ha,hj,hd,hD,hB⟩ := hab
  have hk : a ≤ k :=
    (Nat.le_mul_of_pos_right a (by omega : 0 < a)).trans Nat.lt_two_pow_self.le
  have hc := overhead a j (d*j) b ha hj hD (hb.trans hB)
  have hl : a*a*((25*(d*j)+2)*b) < k-j := by unfold k;omega
  apply (Nat.pow_le_pow_left (width (show 3 ≤ k by omega) (hd.trans hk) (hD.trans hk)) b).trans_lt
  rw [← Nat.pow_mul]
  unfold k
  rw [← Nat.pow_mul]
  exact Nat.pow_lt_pow_right (by decide) hl

def sequence (d start : ℕ) (B : ℕ → ℕ) : ℕ → ℕ
  | 0 => start
  | i+1 => nextSize d (sequence d start B i) (B (sequence d start B i))

variable (d start : ℕ) (B : ℕ → ℕ)

theorem grow (i : ℕ) : sequence d start B i + sequence d start B i < sequence d start B (i+1) :=
  more _ _ _

theorem mono : Monotone (sequence d start B) :=
  (strictMono_nat_of_lt_succ (fun i ↦ (Nat.le_add_right _ _).trans_lt (grow d start B i))).monotone

theorem space (hB : Monotone B) (i m : ℕ) (hm : m ≤ sequence d start B i) :
    (2 + (orbit d (sequence d start B (i+1)) + d*sequence d start B i).choose
      (d*sequence d start B i))^(B m) <
      2^(sequence d start B (i+1) - sequence d start B i) :=
  fits _ _ _ _ (hB hm)

end Weighted.Capacity

end

/-!
# A compressed presentation even at a singular center

The extension F may contain rational functions. The origin of the local
pencil need not be regular. If the determinant is not identically zero,
move to a regular point using constants from the infinite subfield,
compress there, and apply the inverse linear translation on the whole
coefficient table. The identically zero case uses zero parameters.
-/

noncomputable section
set_option autoImplicit false

namespace Weighted.Capacity

open MvPolynomial WSlope WSlope.Param WSlope.Global WScaling.Polynomial
open scoped Classical

variable {K F : Type} [Field K] [Field F] {N t d : ℕ}
    (φ : K →+* F) (M : Square N F) (A : Fin t → Square N F) (c : F)

theorem nonvanish [Infinite K] (p : MvPolynomial (Fin t) F) (hp : p ≠ 0) :
    ∃ r : Fin t → K, MvPolynomial.eval (φ ∘ r) p ≠ 0 := by
  by_contra! h
  apply hp
  have hs := Set.infinite_range_of_injective φ.injective
  apply MvPolynomial.funext_set (fun _ ↦ Set.range φ) (fun _ ↦ hs)
  intro x hx
  have hh : ∀ i, ∃ y, φ y = x i := fun i ↦ hx i (Set.mem_univ i)
  choose r hr using hh
  rw [show x = φ ∘ r from (funext hr).symm,map_zero,h]

theorem shifts (r : Fin t → F) :
    WeightedCube.shift r (C c * (pencil M A).det) =
      C c * (pencil (affine M A r) A).det := by
  let e := Function.Embedding.refl (Fin t)
  have he : atBlock (F := F) e r = WeightedCube.shift r := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp
    · intro i
      rw [atBlock_X]
      change extendBlock e X (e i) + _ = _
      rw [extendBlock_apply]
      simp [WeightedCube.shift]
  rw [← he,atBlock_det]
  rfl

theorem full_box (ha : ∀ i, (A i).rank ≤ d) :
    Inside (box (Fin t) d) (C c * (pencil M A).det) := by
  intro m hm
  by_contra hn
  apply hm
  apply (box_range m).mpr
  intro i
  exact (monomial_le_degreeOf i (mem_support_iff.mpr hn)).trans
    ((degreeOf_C_mul_le _ _ _).trans ((degree_le_rank M A i).trans (ha i)))

def returnModel (d : ℕ) (r : Fin t → K) (i : Local t d) : MvPolynomial (Coord t d) K :=
  ∑ j, C (shiftEntry (box (Fin t) d) (-r) i j) * model t d K j

theorem return_degree (r : Fin t → K) (i : Local t d) :
    (returnModel d r i).totalDegree ≤ response d t := by
  apply totalDegree_finsetSum_le
  intro j _
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,zero_add]
  exact model_degree _

theorem return_at (r : Fin t → K) (z : Coord t d → F) (i : Local t d) :
    eval₂Hom φ z (returnModel d r i) =
      translateVec (box (Fin t) d) (-(φ ∘ r))
        (unpack (box (Fin t) d) (reduced z)) i := by
  have h : φ ∘ (-r) = -(φ ∘ r) := by funext i;simp
  rw [returnModel,map_sum,translateVec,transformVec]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul,eval₂Hom_C,map_shiftEntry,h,model_at]
  rfl

theorem present [Infinite K] (ha : ∀ i, (A i).rank ≤ d) :
    ∃ (g : Local t d → MvPolynomial (Coord t d) K) (z : Coord t d → F),
      (∀ i, (g i).totalDegree ≤ response d t) ∧
      ∀ i, eval₂Hom φ z (g i) =
        coeff (box (Fin t) d i) (C c * (pencil M A).det) := by
  by_cases h : C c * (pencil M A).det = 0
  · exact ⟨0,0,by simp,by simp [h]⟩
  obtain ⟨r,hr⟩ := nonvanish φ _ h
  rw [map_mul,eval_C,eval_pencil_det] at hr
  obtain ⟨z,hz⟩ := pencil_specializes (affine M A (φ ∘ r))
    (right_ne_zero_of_mul hr) c A ha
  rw [← shifts] at hz
  refine ⟨returnModel d r,z,return_degree _,?_⟩
  intro i
  rw [return_at,← hz,translateVec,shift_vector,
    pack_unpack _ _ (shift_inside _ (box_downClosed (d := d)) _ _ (full_box M A c ha)),
    WeightedCube.shift_add,neg_add_cancel,WeightedCube.shift_zero]
  rfl

end Weighted.Capacity

end
