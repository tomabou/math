import WLMI.Tensors.ColorSweep

/-! # Labels on the two disjoint supports of an inner index -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Weave
open Function Finset
variable {K X Y Z W : Type} [Field K] [DecidableEq K] {l m n h t u v d : ℕ}
variable {F : Type*} [CommRing F]

variable {I J M L : Type}
open Matrix
variable {a b c e : ℕ}

namespace Aux
variable {r j k : ℕ}

abbrev Bits (n : ℕ) := Finset (Fin n)
abbrev Sets (n m : ℕ) := ↥(powersetCard m (univ : Bits n))
abbrev Midpoint (n m : ℕ) := Sets n m × (Fin m → Bool)

theorem size_mid (n m : ℕ) : count (Midpoint n m) = n.choose m * 2^m := by
  simp [count,Midpoint,Sets]

theorem sets_le (n m : ℕ) : count (Sets n m) ≤ 2^n := by
  rw [count,Fintype.card_coe]
  exact (card_le_univ _).trans (by simp [Fintype.card_finset])

theorem fixed (s : Sets n m) : #s.val = m := (mem_powersetCard.mp s.property).2

def idxS (s : Sets n m) := Fintype.equivFinOfCardEq (show Fintype.card s.val = m by
  rw [Fintype.card_coe,fixed])

def atJ (z : Midpoint n m) (i : Fin n) : Option Bool :=
  if h : i ∈ z.1.val then some (z.2 (idxS z.1 ⟨i,h⟩)) else none

theorem onJ (z : Midpoint n m) (i : Fin n) : (atJ z i).isSome = true ↔ i ∈ z.1.val := by
  unfold atJ; split <;> simp_all

theorem signed {z w : Midpoint n m} (h : ∀ i, atJ z i = atJ w i) : z = w := by
  have hs : z.1 = w.1 := by
    apply Subtype.ext
    ext i
    rw [← onJ z,← onJ w,h]
  rcases z with ⟨s,v⟩
  rcases w with ⟨u,q⟩
  change s=u at hs
  subst u
  congr 1
  funext j
  obtain ⟨i,rfl⟩ := (idxS s).surjective j
  have e := h i
  simpa [atJ,i.property] using e

structure Coloring (n m b a c : ℕ) where
  row : Sets n m → Fin a → Bits n
  col : Sets n m → Fin c → Bits n
  nameR : Bits n → Fin a
  nameC : Bits n → Fin c
  row_in : ∀ j p, row j p ⊆ j.val
  col_out : ∀ j p, col j p ⊆ j.valᶜ
  col_size : ∀ j p, #(col j p) = b
  matchR : ∀ j p, nameR (row j p) = p
  matchC : ∀ j p, nameC (col j p) = p

def spot (s : Bits n) (i : Fin n) : Bool := decide (i ∈ s)
@[simp] theorem spot_on (s : Bits n) (i : Fin n) : spot s i = true ↔ i ∈ s :=
  decide_eq_true_iff

def lit (x : Fin n → Bool) : Bits n := univ.filter fun i => x i = true
@[simp] theorem mem_lit (x : Fin n → Bool) (i : Fin n) : i ∈ lit x ↔ x i = true := by
  simp [lit]

@[simp] theorem lit_spot (s : Bits n) : lit (spot s) = s := by ext; simp

end Aux
end WLMI.Weave
end

/-! # Equality of weights eliminates all extra terms in the local expansion -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Weave
open Function Finset
variable {K X Y Z W : Type} [Field K] [DecidableEq K] {l m n h t u v d : ℕ}
variable {F : Type*} [CommRing F]

variable {I J M L : Type}
open Matrix
variable {a b c e : ℕ}

namespace Aux
variable {r j k : ℕ}

namespace Coloring
variable (T : Coloring n m b a c)

def rowCode (x : Fin a × Midpoint n m) (i : Fin n) : Line :=
  (atJ x.2 i).map fun t => (t,spot (T.row x.2.1 x.1) i)
def colCode (y : Midpoint n m × Fin c) (i : Fin n) : Leg :=
  (atJ y.1 i,spot (T.col y.1.1 y.2) i)
def ans (j : Midpoint n m) (p : Fin a) (q : Fin c) (i : Fin n) : Face :=
  (spot (T.row j.1 p) i,spot (T.col j.1 q) i)

theorem first (x : Fin a × Midpoint n m) (i : Fin n) :
    symb (T.rowCode x i) = atJ x.2 i := by
  unfold symb rowCode; cases atJ x.2 i <;> rfl

theorem second (x : Fin a × Midpoint n m) (i : Fin n) :
    bit (T.rowCode x i) = spot (T.row x.2.1 x.1) i := by
  unfold bit rowCode
  cases h : atJ x.2 i
  · have he : i ∉ T.row x.2.1 x.1 := fun hi => by
      have e := (onJ x.2 i).mpr (T.row_in x.2.1 x.1 hi)
      rw [h] at e; contradiction
    simp [spot,he]
  · rfl

theorem unique (x : Fin a × Midpoint n m) (y : Midpoint n m × Fin c)
    (z : Fin n → Face) (hz : #(lit fun i => (z i).2) = b)
    (h : ∀ i, entry (T.rowCode x i) (T.colCode y i) (z i) ≠ 0) :
    x.2 = y.1 ∧ z = T.ans x.2 x.1 y.2 := by
  have hh (i) := local_rule _ _ _ (h i)
  have sub : y.1.1.val ⊆ x.2.1.val := by
    intro i hi
    rw [← onJ,← T.first]
    exact (hh i).1 ((onJ y.1 i).mpr hi)
  have he := eq_of_subset_of_card_le sub (by rw [fixed,fixed])
  have hh' (i) := (hh i).2 (by
    rw [T.first]
    change (atJ x.2 i).isSome = (atJ y.1 i).isSome
    rw [Bool.eq_iff_iff,onJ,onJ,he])
  have eq : x.2 = y.1 := signed fun i => (T.first x i).symm.trans (hh' i).1
  have sub' : T.col y.1.1 y.2 ⊆ lit (fun i => (z i).2) := by
    intro i hi
    exact (mem_lit _ _).mpr ((hh' i).2.1 ((spot_on _ _).mpr hi))
  have he' := eq_of_subset_of_card_le sub' (by rw [hz,T.col_size])
  refine ⟨eq,?_⟩
  funext i
  have e : (T.colCode y i).2 = (z i).2 := by
    change spot (T.col y.1.1 y.2) i = _
    rw [Bool.eq_iff_iff,spot_on,he',mem_lit]
  apply Prod.ext
  · exact ((hh' i).2.2 e).1.symm.trans (T.second x i)
  · rw [eq]; exact e.symm

theorem exact_entry (j : Midpoint n m) (p : Fin a) (q : Fin c) (i : Fin n) :
    entry (T.rowCode (p,j) i) (T.colCode (j,q) i) (T.ans j p q i) = 1 := by
  have h := local_unit (T.rowCode (p,j) i) (spot (T.col j.1 q) i)
  rw [T.first,T.second] at h
  apply h
  intro he
  have hn := mem_compl.mp (T.col_out j.1 q ((spot_on _ _).mp he))
  unfold atJ; simp [hn]

def dest (z : Fin n → Face) : Fin a × Fin c :=
  (T.nameR (lit fun i => (z i).1),T.nameC (lit fun i => (z i).2))

theorem dest_ans (j : Midpoint n m) (p : Fin a) (q : Fin c) :
    T.dest (T.ans j p q) = (p,q) := by
  simp [dest,ans,lit_spot,T.matchR,T.matchC]

theorem weight_ans (j : Midpoint n m) (p : Fin a) (q : Fin c) :
    #(lit fun i => (T.ans j p q i).2) = b := by
  simp [ans,lit_spot,T.col_size]

end Coloring
end Aux
end WLMI.Weave
end

/-! # The matrix multiplication tensor with concrete product indices -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Weave
open Function Finset
variable {K X Y Z W : Type} [Field K] [DecidableEq K] {l m n h t u v d : ℕ}
variable {F : Type*} [CommRing F]
open scoped Classical
variable {I J M L : Type}
open Matrix
variable {a b c e : ℕ}

variable [Fintype I] [Fintype J] [Fintype M] [Nonempty I] [Nonempty J] [Nonempty M]

abbrev mm (I J M : Type) [Fintype I] [Fintype J] [Fintype M] [Nonempty I] [Nonempty J]
    [Nonempty M] : Tri F :=
  tri fun (i : I × J) (j : J × M) (k : I × M) => delta i.2 j.1 * delta (i.1,j.2) k

theorem project_both {P : Tri F} (x : X → P.X) (y : Y → P.Y)
    (z : P.Z → F) (i : X) (j : Y) :
    P.eval (fun v => project x v i) (fun w => project y w j) z =
      ∑ k, P.val (x i) (y j) k * z k := by
  unfold Tri.eval
  rw [sum_eq_single (x i)]
  · rw [sum_eq_single (y j)]
    · simp [project]
    · intro u _ hu; simp [project,delta_ne hu]
    · simp
  · intro u _ hu; simp [project,delta_ne hu]
  · simp

end WLMI.Weave
end

/-! # Reading a dense matrix product from the five-term expansion -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Weave
open Function Finset
variable {K X Y Z W : Type} [Field K] [DecidableEq K] {l m n h t u v d : ℕ}
variable {F : Type*} [CommRing F]

variable {I J M L : Type}
open Matrix
variable {a b c e : ℕ}

namespace Aux
variable {r j k : ℕ}

namespace Coloring
variable (T : Coloring n m b a c)

abbrev rolls (n : ℕ) (F : Type*) [CommRing F] : Tri F :=
  tri fun (x : Fin n → Line) (y : Fin n → Leg) (z : Fin n → Face) =>
    ∏ i, (entry (x i) (y i) (z i):F)

def route (z : Fin n → Face) (k : Fin a × Fin c) : F :=
  if #(lit fun i => (z i).2) = b then delta (T.dest z) k else 0

theorem nonzero (x : Fin a × Midpoint n m) (y : Midpoint n m × Fin c)
    (z : Fin n → Face) (k : Fin a × Fin c)
    (h : (∏ i, (entry (T.rowCode x i) (T.colCode y i) (z i) : F)) * T.route z k ≠ 0) :
    x.2 = y.1 ∧ z = T.ans x.2 x.1 y.2 := by
  apply T.unique
  · by_contra e; exact h (by simp [route,e])
  intro i hi
  apply h
  apply mul_eq_zero_of_left
  apply prod_eq_zero (mem_univ i)
  rw [hi,Int.cast_zero]

theorem ans_val (j : Midpoint n m) (p : Fin a) (q : Fin c) :
    (∏ i, (entry (T.rowCode (p,j) i) (T.colCode (j,q) i) (T.ans j p q i) : F)) = 1 := by
  apply prod_eq_one
  intro i _
  rw [T.exact_entry,Int.cast_one]

variable [NeZero a] [NeZero c] [Nonempty (Midpoint n m)]
theorem draw :
    Tri.Maps (rolls n F) (mm (Fin a) (Midpoint n m) (Fin c))
      (project T.rowCode) (project T.colCode) (Matrix.of T.route) := by
  rintro ⟨p,j⟩ ⟨j',q⟩ k
  rw [project_both]
  simp only [of_apply,rolls,tri]

  by_cases h : j=j'
  · subst j'
    rw [sum_eq_single (T.ans j p q)]
    · rw [T.ans_val,route,ite_eq_left (T.weight_ans ..),T.dest_ans,delta_self]
    · exact fun z _ hz => Classical.byContradiction fun h => hz (T.nonzero _ _ _ _ h).2
    · simp
  · rw [delta_ne h,zero_mul]
    exact (sum_eq_zero fun z _ => Classical.byContradiction fun e => h (T.nonzero _ _ _ _ e).1).symm

end Coloring
end Aux
end WLMI.Weave
end

/-! # Keeping every summand and selecting a largest layer -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Weave
open Function Finset
variable {K X Y Z W : Type} [Field K] [DecidableEq K] {l m n h t u v d : ℕ}
variable {F : Type*} [CommRing F]

variable {I J M L : Type}
open Matrix
variable {a b c e : ℕ}

namespace Aux
variable {r j k : ℕ}

def ways (n m : ℕ) := 4^m * n.choose m

theorem ways_id (n m : ℕ) : ways n (m+1)*(m+1) = ways n m * (4*(n-m)) := by
  unfold ways
  rw [mul_assoc,Nat.choose_succ_right_eq,pow_succ]
  ring

theorem way_up (hm : m < 4*d) : ways (5*d) m ≤ ways (5*d) (m+1) := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos m)
  rw [ways_id]
  exact Nat.mul_le_mul_left _ (by omega)

theorem way_down (hm : 4*d ≤ m) : ways (5*d) (m+1) ≤ ways (5*d) m := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos m)
  rw [ways_id]
  exact Nat.mul_le_mul_left _ (by omega)

theorem largest (d m : ℕ) : ways (5*d) m ≤ ways (5*d) (4*d) := by
  rcases le_total m (4*d) with h|h
  · induction h using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ k hk ih => exact (way_up hk).trans ih
  · induction m,h using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih => exact (way_down hk).trans ih

theorem total_ways (n : ℕ) : ∑ i ∈ range (n+1), ways n i = 5^n := by
  simpa [ways] using (add_pow (4:ℕ) 1 n).symm

theorem peak_upper (d : ℕ) : ways (5*d) (4*d) ≤ 5^(5*d) := by
  rw [← total_ways]
  exact single_le_sum (f:=ways (5*d)) (fun _ _ => Nat.zero_le _)
    (mem_range.mpr (by omega))

theorem peak_lower (d : ℕ) : 5^(5*d) ≤ (5*d+1)*ways (5*d) (4*d) := by
  rw [← total_ways]
  exact (sum_le_card_nsmul _ _ _ (fun i _ => largest d i)).trans
    (by rw [card_range,smul_eq_mul])

theorem peak_bin (d : ℕ) : 2^d ≤ (d+1)*d.choose (d/2) := by
  rw [← Nat.sum_range_choose]
  exact (sum_le_card_nsmul _ _ _ (fun i _ => Nat.choose_le_middle i d)).trans
    (by rw [card_range,smul_eq_mul])

theorem ways_eq (n m : ℕ) : ways n m = 2^m * count (Midpoint n m) := by
  rw [ways,size_mid,show (4:ℕ) = 2*2 by decide,mul_pow]; ring

def rows (n m : ℕ) : ℕ := 2^m / (2*n+1)
def inner (n m : ℕ) : ℕ := n.choose m * 2^m
def loss (n : ℕ) : ℕ := (n+1)*(2*(2*n+1))

theorem rows_le (n m : ℕ) : rows n m ≤ 2^m := Nat.div_le_self _ _
theorem rows_mul (n m : ℕ) : rows n m * (2*n+1) ≤ 2^m := Nat.div_mul_le_self _ _

theorem dim_le (d : ℕ) :
    rows (5*d) (4*d) * inner (5*d) (4*d) ≤ 5^(5*d) := by
  apply le_trans _ (peak_upper d)
  rw [ways_eq,size_mid]
  exact Nat.mul_le_mul_right _ (rows_le ..)

theorem dim_ge (hd : 2*(5*d)+1 ≤ 2^(4*d)) :
    5^(5*d) ≤ loss (5*d)*(rows (5*d) (4*d)*inner (5*d) (4*d)) := by
  have h : 2^(4*d) ≤ (2*(2*(5*d)+1))*rows (5*d) (4*d) := by
    have e := Nat.mod_add_div (2^(4*d)) (2*(5*d)+1)
    have f := Nat.mod_lt (2^(4*d)) (by omega : 0 < 2*(5*d)+1)
    have hg := Nat.le_mul_of_pos_right (2*(5*d)+1) (Nat.div_pos hd (by omega))
    unfold rows; rw [mul_assoc]
    omega
  apply (peak_lower d).trans
  rw [ways_eq,size_mid,loss,mul_assoc]
  apply Nat.mul_le_mul_left
  rw [← mul_assoc (2*(2*(5*d)+1))]
  exact Nat.mul_le_mul_right _ h

end Aux
end WLMI.Weave
end

/-! # A rectangular product with a fully charged long coordinate -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Weave
open Function Finset
variable {K X Y Z W : Type} [Field K] [DecidableEq K] {l m n h t u v d : ℕ}
variable {F : Type*} [CommRing F]
open scoped Classical
variable {I J M L : Type}
open Matrix
variable {a b c e : ℕ}

open Filter

theorem Expo.rate (b c : ℕ) : Expo (fun n => b^(c*n)) := by
  simp only [pow_mul]; exact Expo.grow _

namespace Aux
def wide (k : ℕ) := rows (5*(8*k)) (4*(8*k))
def other (k : ℕ) := inner (5*(8*k)) (4*(8*k))
def rank (k : ℕ) := 5^(5*(8*k))
def toll (k : ℕ) := loss (5*(8*k))
def enough (k : ℕ) : Prop := (8*k+1)*(2*(5*(8*k))+1) ≤ 2^k

theorem high (k : ℕ) : rank k ≤ 2^(120*k) := by
  apply le_trans (Nat.pow_le_pow_left (show 5 ≤ 2^3 by decide) _)
  rw [← pow_mul,show 3*(5*(8*k))=120*k by ring]

theorem pay {k : ℕ} (hk : enough k) : 2*(5*(8*k))+1 ≤ 2^(4*(8*k)) := by
  exact (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (hk.trans
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem space {k : ℕ} (hk : enough k) : 2^(2*k)*(2*(5*(8*k))+1) ≤ (8*k).choose (4*k) := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 8*k+1 by omega)
  have h := peak_bin (8*k)
  rw [show 8*k/2=4*k by omega] at h
  apply le_trans _ h
  rw [mul_left_comm]
  apply (Nat.mul_le_mul_left _ hk).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem fixed_bounds {k : ℕ} (hk : enough k) :
    1 ≤ wide k ∧ 1 ≤ other k ∧ wide k * other k ≤ rank k ∧
    rank k ≤ toll k * (wide k * other k) :=
  ⟨Nat.div_pos (pay hk) (by omega),Nat.mul_pos (Nat.choose_pos (by omega)) (by positivity),
    dim_le _,dim_ge (pay hk)⟩

variable {f g p q : ℕ → ℕ}

theorem abundant {g : ℕ} (hg : 1 ≤ g) : ∀ᶠ n in atTop, enough (g*n) := by
  have p := (Poly.const 8).mul ((Poly.const g).mul Poly.nat)
  have h := ((p.add (Poly.const 1)).mul
    (((Poly.const 2).mul ((Poly.const 5).mul p)).add (Poly.const 1))).tiny 1
  filter_upwards [h] with n he
  rw [pow_one] at he
  exact he.trans (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ hg))

end Aux
end WLMI.Weave
end

/-! # Positivity under fixed powers -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Weave
open Function Finset
variable {K X Y Z W : Type} [Field K] [DecidableEq K] {l m n h t u v d : ℕ}
variable {F : Type*} [CommRing F]
open scoped Classical
variable {I J M L : Type}
open Matrix
variable {a b c e : ℕ}

open Filter
variable {P Q S T : ℕ → Shape ℤ} {f g u' v' : ℕ → ℕ}

theorem Pos.pow (h : Pos f) (d : ℕ) : Pos (fun i => f i^d) :=
  h.mono fun _ he => Nat.one_le_pow _ _ he

end WLMI.Weave
end

/-! # Paying for the auxiliary factors and using their long coordinates -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Weave
open Function Finset
variable {K X Y Z W : Type} [Field K] [DecidableEq K] {l m n h t u v d : ℕ}
variable {F : Type*} [CommRing F]
open scoped Classical
variable {I J M L : Type}
open Matrix
variable {a b c e : ℕ}

open Filter
variable {P Q S T : ℕ → Shape ℤ} {f g u' v' : ℕ → ℕ}

variable {z r a' : ℕ → ℕ}

def source (x y d : ℕ) (a v r : ℕ → ℕ) (i : ℕ) :=
  (x*y)^(d*i)*a i*(v i)^3*r i

def top (x d : ℕ) (v j : ℕ → ℕ) (i : ℕ) := x^(d*i)*v i*j i
def bottom (y d : ℕ) (v k : ℕ → ℕ) (i : ℕ) := y^(d*i)*(v i*v i)*k i

theorem source_bound {x y d : ℕ} {a v r j k p : ℕ → ℕ}
    (hr : r n ≤ p n * (j n*k n)) :
    source x y d a v r n ≤ a n*p n*(top x d v j n * bottom y d v k n) := by
  unfold source top bottom
  apply (Nat.mul_le_mul_left _ hr).trans
  rw [mul_pow,pow_succ,pow_two]
  exact le_of_eq (by ac_rfl)

end WLMI.Weave
end

/-! # A single rectangular tradeoff for the subsequent algorithms -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Weave
open Function Finset
variable {K X Y Z W : Type} [Field K] [DecidableEq K] {l m n h t u v d : ℕ}
variable {F : Type*} [CommRing F]
open scoped Classical
variable {I J M L : Type}
open Matrix
variable {a b c e : ℕ}

def Rates (a b c : ℕ) :=
  1 ≤ c ∧ 93*(a+1) ≤ 200*c ∧ b+1 ≤ 2*c

theorem rates {p d : ℕ} (hp : 5000 ≤ p) (hd : 1 ≤ d) :
    Rates (((p+5)*240+122)*d) (((p+5)*210+122)*d) (p*112*d) := by
  have e := Nat.mul_le_mul_right d hp
  unfold Rates
  ring_nf at e ⊢
  omega

end WLMI.Weave
end
