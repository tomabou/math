import WLMI.Algebra.Wood

/-!
# Columns in coordinates of a mixed and pure basis

A red choice sets a diagonal entry to zero. The list of these positions
has length at most r and is stored as a padded panel. Repeated padding
is harmless because each actual column uses just one panel position.
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Skin
open Matrix Function WLMI.Flag Gauss Finset
variable {K : Type} [Field K] {r n : ℕ} {A : Pack K n r} {a : Colors n}
  {y : Fin n → K} {f : Fin r → Fin n}

def anchor (A : Pack K n r) (a : Colors n) (y : Fin n → K) : Sq K n :=
  Matrix.of fun i j => if a j then red A i j else view A i (j,false) + y j * red A i j

theorem anchor_small (h : (anchor A a y).det ≠ 0) :
    #(univ.filter (fun i => a i = true)) ≤ r := by
  let s := univ.filter (fun i => a i = true)
  have hh : Indep A.2.1 s := by
    apply Indep.test.mpr
    intro c hc
    have hl := Matrix.linearIndependent_col_iff.mpr
      (Matrix.nonsingular_iff_det_ne_zero.mpr h)
    apply Fintype.linearIndependent_iff.mp (hl.comp (fun j : s => j.val) Subtype.val_injective) c
    funext i
    have hv (j : s) : a j.val = true := (mem_filter.mp j.property).2
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply,Matrix.col_apply,
      anchor,of_apply,hv,ite_true,red,Pi.zero_apply]
    simp only [Matrix.mul_apply,mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro k _
    rw [← mul_zero (A.1 i k),← hc k,mul_sum]
    apply sum_congr rfl; intro _ _; ring
  exact hh.card_le

abbrev Board (K : Type) (n r : ℕ) :=
  Mat K n r × Mat K r n × Mat K n r × (Fin r → Fin n) × Colors n × (Fin n → K)
namespace Board
def X (C : Board K n r) := C.1
def Y (C : Board K n r) := C.2.1
def Z (C : Board K n r) := C.2.2.1
def slots (C : Board K n r) := C.2.2.2.1
def active (C : Board K n r) := C.2.2.2.2.1
def beta (C : Board K n r) := C.2.2.2.2.2

def crimson (C : Board K n r) := C.X * C.Y
def edge (C : Board K n r) : Sq K n :=
  1+(C.Z-Wood.cols (K:=K) C.slots) * Wood.map C.slots C.active
def showA (C : Board K n r) : Family K n :=
  Matrix.of fun i e => if e.2 then C.crimson i e.1 else
    C.edge i e.1 - C.beta e.1 * C.crimson i e.1

variable {C : Board K n r} {j : Fin n} {k : Fin r}

theorem edge_off (hj : C.active j = false) (i : Fin n) :
    C.edge i j = (1 : Sq K n) i j := by rw [edge,Matrix.add_apply,Wood.map_false _ hj,add_zero]

theorem edge_on (hk : Wood.position C.slots j = some k) (hf : C.slots k = j)
    (hj : C.active j = true) (i : Fin n) : C.edge i j = C.Z i k := by
  rw [edge,Matrix.add_apply,Wood.map_true _ hk hj,Matrix.sub_apply]
  simp [Wood.cols,one_apply,hf]

theorem gross_eq (C : Board K n r) (v : Fin n → K) :
    gross C.showA v =
    1 + (C.X * (C.Y * diagonal (v-C.beta)) +
      (C.Z-Wood.cols C.slots)*Wood.map C.slots C.active) := by
  rw [← Matrix.mul_assoc]
  ext i j
  simp only [gross,showA,of_apply,ite_true,Bool.false_eq_true,ite_false,
    edge,crimson,Matrix.add_apply,mul_diagonal,Pi.sub_apply]
  ring

def rebase (C : Board K n r) (v : Fin n → K) : Pack K n r :=
  ((Wood.pair C.X (C.Z-Wood.cols C.slots) (C.Y*diagonal (v-C.beta))
    (Wood.map C.slots C.active)).1,C.Y,v)

theorem rebase_ok {v : Fin n → K} (h : (gross C.showA v).det ≠ 0) :
    view (C.rebase v) = (gross C.showA v)⁻¹*C.showA := by
  apply view_eq
  · rw [colors_mul]
    simp only [red,rebase,Wood.pair_ok (C.gross_eq v).symm h,Matrix.mul_assoc]
    rfl
  · change gross _ v = _
    rw [gross_mul,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h)]

end Board

def diffCoef (A : Pack K n r) (a : Colors n) (y : Fin n → K) :=
  fun j => if a j then (1:K) else y j-A.2.2 j

def setup (A : Pack K n r) (a : Colors n) (y : Fin n → K) (f : Fin r → Fin n) : Board K n r :=
  let W := Wood.pair A.1 (Wood.cols f) (A.2.1*diagonal (diffCoef A a y)) (-Wood.map f a)
  (W.1,A.2.1,W.2,f,a,fun i => if a i then A.2.2 i else y i)

theorem anchor_formula (hf : Wood.Lists f a) :
    1 + (A.1*(A.2.1*diagonal (diffCoef A a y)) + Wood.cols (K:=K) f*(-Wood.map f a)) =
      anchor A a y := by
  rw [← Matrix.mul_assoc,Matrix.mul_neg]
  ext i j
  rw [Matrix.add_apply,Matrix.add_apply,mul_diagonal,Matrix.neg_apply,Wood.map_cols hf]
  cases hj : a j <;> simp [anchor,red,diffCoef,hj]; ring

theorem setup_ok (hf : Wood.Lists f a) (h : (anchor A a y).det ≠ 0) :
    (setup A a y f).showA = (anchor A a y)⁻¹ * view A := by
  let H := anchor A a y
  let C := setup A a y f
  have hx : C.X = H⁻¹*A.1 := by
    simp only [C,Board.X,setup,Wood.pair_ok (anchor_formula hf) h]; rfl
  have hz : C.Z = H⁻¹*Wood.cols f := by
    simp only [C,Board.Z,setup,Wood.pair_ok (anchor_formula hf) h]; rfl
  have hr : C.crimson = H⁻¹ * red A := by rw [Board.crimson,hx,Matrix.mul_assoc]; rfl
  ext i e
  rcases e with ⟨j,_|_⟩
  · change C.edge i j-C.beta j*C.crimson i j = _
    rw [hr]
    cases hj : a j
    · rw [Board.edge_off (C:=C) hj]
      have hh : (H⁻¹ * H) i j = (1:Sq K n) i j := by
        rw [nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h)]
      have he : C.beta j = y j := by simp [C,Board.beta,setup,hj]
      rw [he,← hh]
      change _ = (H⁻¹ * view A) i (j,false)
      rw [mul_apply,mul_apply,mul_apply]
      simp only [H,anchor,of_apply,hj,Bool.false_eq_true,ite_false,mul_add,sum_add_distrib,mul_sum]
      rw [sub_eq_iff_eq_add]; congr 1; apply sum_congr rfl; intro _ _; ring
    · obtain ⟨k,hk,he⟩ := Wood.locate_ok f (hf j hj)
      rw [Board.edge_on (C:=C) hk he hj,hz]
      have hv : C.beta j = A.2.2 j := by simp [C,Board.beta,setup,hj]
      rw [hv]
      change _ = (H⁻¹ * view A) i (j,false)
      simp only [mul_apply,view_blue,Wood.cols,of_apply,one_apply,he,mul_sub,sum_sub_distrib,mul_sum]
      congr 1; apply sum_congr rfl; intro _ _; ring
  · change C.crimson i j = (H⁻¹ * view A) i (j,true)
    rw [hr]; rfl

end WLMI.Skin
end

/-!
# Factoring a triangular product in a price-adapted basis

Complete the right factor with extra unit columns of price zero. A
maximum price basis makes both factors triangular simultaneously.
It also computes the largest visible column price in every row.
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Skin
open Matrix Function WLMI.Flag Gauss Finset
variable {K : Type} [Field K] {n r m : ℕ}
  {X : Mat K m r} {Y : Mat K r n} {q : Wt n} {p : Wt m}

structure BasisFor (Y : Mat K r n) (q : Wt n) (M : Sq K r) (w : Wt r) : Prop where
  regular : M.det ≠ 0
  major : Upper (M⁻¹*Y) w q
  seen : ∀ i, w i = 0 ∨ (∃ j, w i = q j ∧ ∀ k, M k i = Y k j)

def guide (Y : Mat K r n) : Mat K r (n+r) := Wood.side Y 1
def zeros (q : Wt n) (r : ℕ) := catV q (0 : Wt r)

theorem span_guide {v : Fin r → Fin (n+r)} (h : ∀ e, Normalize.Sees (guide Y) (zeros q r) v e) :
    (Normalize.minor (guide Y) v).det ≠ 0 := by
  intro hz
  obtain ⟨z,hn,hz⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hz
  apply hn
  funext i
  suffices Matrix.vecMul z (guide Y) (hi n i) = 0 by simpa [Matrix.vecMul,dotProduct,guide,one_apply] using this
  by_contra he
  obtain ⟨j,_,hj⟩ := h _ z he
  exact hj (congrFun hz j)

def core (Y : Mat K r n) (q : Wt n) (v : Fin r → Fin (n+r)) :=
  (Normalize.minor (guide Y) v,zeros q r ∘ v)

theorem core_ok {v : Fin r → Fin (n+r)} (h : ∀ e, Normalize.Sees (guide Y) (zeros q r) v e) :
    BasisFor Y q (core Y q v).1 (core Y q v).2 := by
  let M := Normalize.minor (guide Y) v
  have hm := span_guide h
  refine ⟨hm,?_,?_⟩
  · intro i e he
    have hi : Matrix.vecMul (M⁻¹ i) (guide Y) (lo r e) ≠ 0 := by
      simpa [Matrix.vecMul,dotProduct,guide,mul_apply,M,core] using he
    obtain ⟨j,hj,hn⟩ := h _ _ hi
    have hij : i = j := by
      change (M⁻¹ * M) i j ≠ 0 at hn
      rw [nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hm),one_apply] at hn
      exact of_not_not (fun h => hn (ite_eq_right h))
    subst j
    simpa [core,zeros] using hj
  · intro i
    obtain ⟨e,he⟩ := (slot n r).surjective (v i)
    cases e with
    | inl j =>
      change lo r j = _ at he
      exact .inr ⟨j,by simp [core,zeros,← he],fun k => by simp [core,guide,Normalize.minor,← he]⟩
    | inr j =>
      change hi n j = _ at he
      exact .inl (by simp [core,zeros,← he])

variable {M : Sq K r} {w : Wt r}
theorem BasisFor.left (h : BasisFor Y q M w) (hp : ∀ i, 0 ≤ p i) (he : Upper (X*Y) p q) :
    Upper (X*M) p w := by
  intro i k hne
  rcases h.seen k with hz | ⟨j,hw,hc⟩
  · exact hz.le.trans (hp i)
  · exact hw.le.trans (he i j (by simpa only [Matrix.mul_apply,hc] using hne))

theorem BasisFor.prod (h : BasisFor Y q M w) (X : Mat K m r) :
    X*M*(M⁻¹*Y) = X*Y := by
  rw [← Matrix.mul_assoc,Matrix.mul_assoc X M,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.regular),
    Matrix.mul_one]

theorem cut_product {U : Mat K m r} {V : Mat K r n}
    (h : Upper U p w) (g : Upper V w q) :
    cut U p w * cut V w q = cut (U*V) p q := by
  ext i j
  simp only [Matrix.mul_apply,cut_apply,Finset.ite_sum_zero]
  apply sum_congr rfl
  intro k _
  by_cases ha : U i k = 0
  · simp [ha]
  by_cases hb : V k j = 0
  · simp [hb]
  have hh := h i k ha
  have hg := g k j hb
  by_cases he : q j = p i
  · have ha := le_antisymm hh (he ▸ hg)
    rw [ha,he]; simp
  · by_cases hf : w k = p i
    · simp [hf,he]
    · simp [hf,he]

theorem BasisFor.cut (h : BasisFor Y q M w) (hp : ∀ i, 0 ≤ p i) (he : Upper (X*Y) p q) :
    Flag.cut (X*M) p w * Flag.cut (M⁻¹*Y) w q = Flag.cut (X*Y) p q := by
  rw [cut_product (h.left hp he) h.major,h.prod]

variable [DecidableEq K]

def focus (U : Mat K m r) (w : Wt r) : Wt m :=
  fun i => peak (fun k => if U i k = 0 then 0 else w k)

theorem peak_le {v : Wt r} {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, v i ≤ c) : peak v ≤ c := by
  unfold peak
  generalize List.finRange r = l
  induction l with
  | nil => exact hc
  | cons j l ih => exact max_le (h j) ih

theorem BasisFor.focus (h : BasisFor Y q M w) (X : Mat K m r) (i : Fin m) :
    ∀ c, Skin.focus (X*M) w i ≤ c ↔ 0 ≤ c ∧ ∀ j, (X*Y) i j ≠ 0 → q j ≤ c := by
  intro c
  constructor
  · intro hc
    have hh : ∀ k, (X*M) i k ≠ 0 → w k ≤ c := fun k hk =>
      le_trans (by simpa [hk,Skin.focus] using peak_ge (fun k => if (X*M) i k = 0 then 0 else w k) k) hc
    refine ⟨(Cert.peak_nonneg _).trans hc,fun j hj => ?_⟩
    rw [← h.prod X,Matrix.mul_apply] at hj
    obtain ⟨k,_,hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
    exact (h.major _ _ (right_ne_zero_of_mul hk)).trans (hh k (left_ne_zero_of_mul hk))
  · rintro ⟨hc,hh⟩
    apply peak_le hc
    intro k
    split
    · exact hc
    · next hn =>
      rcases h.seen k with hz | ⟨j,hw,hj⟩
      · exact hz.le.trans hc
      · exact hw.le.trans (hh j (by simpa only [Matrix.mul_apply,hj] using hn))

end WLMI.Skin
end

/-! # Filtering two narrow factors while retaining the diagonal correction -/
noncomputable section
namespace WLMI.Skin.Board
open Matrix Function WLMI.Flag Gauss Finset
variable {K : Type} [Field K] {n r : ℕ} {C : Board K n r}
  {M : Sq K r} {w : Wt r} {z : Price n} {p : Wt n}

def rd (z : Price n) : Wt n := fun i => z (i,true)
def bl (z : Price n) : Wt n := fun i => z (i,false)

structure Respect (C : Board K n r) (p : Wt n) (z : Price n) : Prop where
  list : Wood.Lists C.slots C.active
  live : ∀ j, C.active j = true → rd z j = p j ∧ ∀ i, C.crimson i j = (1:Sq K n) i j
  cold : ∀ j, C.active j = false → bl z j = p j ∧ (C.beta j = 0 ∨ bl z j = rd z j)
  bound : Upper C.showA p z
  nn : ∀ i, 0 ≤ p i

def trim (C : Board K n r) (p : Wt n) (z : Price n) (M : Sq K r) (w : Wt r) :
    Board K n r :=
  (cut (C.X*M) p w,cut (M⁻¹*C.Y) w (rd z),cut C.Z p (bl z ∘ C.slots),
    C.slots,C.active,fun j => if bl z j = rd z j then C.beta j else 0)

theorem Respect.red (h : Respect C p z) (hb : BasisFor C.Y (rd z) M w) :
    (trim C p z M w).crimson = cut C.crimson p (rd z) :=
  hb.cut h.nn (fun i j he => h.bound i (j,true) he)

theorem Respect.edge (h : Respect C p z) (M : Sq K r) (w : Wt r) :
    (trim C p z M w).edge = cut C.edge p (bl z) := by
  ext i j
  cases hj : C.active j
  · rw [edge_off (C:=trim C p z M w) hj,cut_apply,edge_off hj,one_apply]
    by_cases hi : i = j
    · rw [hi,(h.cold _ hj).1]; simp
    · simp [hi]
  · obtain ⟨k,hk,he⟩ := Wood.locate_ok C.slots (h.list j hj)
    rw [edge_on (C:=trim C p z M w) hk he hj,cut_apply,edge_on hk he hj]
    change cut C.Z p (bl z ∘ C.slots) i k = _
    rw [cut_apply,Function.comp_apply,he]

theorem Respect.zero (h : Respect C p z) {i j : Fin n} (hb : bl z j = p i)
    (hne : bl z j ≠ rd z j) : C.beta j * C.crimson i j = 0 := by
  cases hj : C.active j
  · exact mul_eq_zero_of_left ((h.cold j hj).2.resolve_right hne) _
  · have he := h.live j hj
    have hi : i ≠ j := fun e => hne ((hb.trans (congrArg p e)).trans he.1.symm)
    rw [he.2,one_apply,ite_eq_right hi,mul_zero]

theorem Respect.trim_ok (h : Respect C p z) (hb : BasisFor C.Y (rd z) M w) :
    (trim C p z M w).showA = cut C.showA p z := by
  ext i e
  rcases e with ⟨j,_|_⟩
  · change (trim C p z M w).edge i j - (trim C p z M w).beta j *
      (trim C p z M w).crimson i j = _
    rw [h.edge,h.red hb,cut_apply,cut_apply,cut_apply]
    change _ - (if bl z j = rd z j then C.beta j else 0) * _ =
      if bl z j = p i then C.edge i j-C.beta j*C.crimson i j else 0
    by_cases he : bl z j = rd z j
    · rw [ite_eq_left he,← he]; split <;> simp
    cases ht : decide (bl z j = p i)
    · simp [he,of_decide_eq_false ht]
    · have hs := of_decide_eq_true ht
      simp [hs,h.zero hs he]
  · change (trim C p z M w).crimson i j = cut C.crimson p (rd z) i j
    rw [h.red hb]

theorem live_setup {A : Pack K n r} {a : Colors n} {y : Fin n → K} {f : Fin r → Fin n}
    (hf : Wood.Lists f a) (h : (anchor A a y).det ≠ 0)
    (j : Fin n) (hj : a j = true) (i : Fin n) :
    (setup A a y f).crimson i j = (1:Sq K n) i j := by
  change (setup A a y f).showA i (j,true) = _
  rw [setup_ok hf h,← nonsing_inv_mul (anchor A a y) (isUnit_iff_ne_zero.mpr h),mul_apply,mul_apply]
  apply sum_congr rfl
  intro k _
  rw [show anchor A a y k j = view A k (j,true) from ite_eq_left hj]

end WLMI.Skin.Board
end

/-! # Reading the external prices without expanding the representation -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Skin
open Matrix Function WLMI.Flag Gauss Finset Model
variable {K : Type} [Field K] [DecidableEq K] {n m r t : ℕ} {A : Pack K (n+m) r}
  {b : Colors n} {x : Vec K m}

def flags (b : Colors n) (m : ℕ) := catV b (fun _ : Fin m => false)
def raw (n : ℕ) (x : Vec K m) := catV (0 : Vec K n) x
def corner (A : Pack K (n+m) r) (b : Colors n) (x : Vec K m) :=
  anchor A (flags b m) (raw n x)

theorem corner_form (A : Pack K (n+m) r) (b : Colors n) (x : Vec K m) :
    corner A b x = form (view A) b x := by
  ext i j
  obtain ⟨k,rfl⟩ := (slot n m).surjective j
  cases k with
  | inl j =>
    change anchor _ _ _ i (lo m j) = form _ _ _ i (lo m j)
    cases hj : b j <;> simp [anchor,form,flags,raw,hj]
  | inr j =>
    change anchor _ _ _ i (hi n j) = form _ _ _ i (hi n j)
    simp [anchor,form,flags,raw]

theorem regular (h : Reliable (divide (view A)) (pick b) x) : (corner A b x).det ≠ 0 := by
  have hh := h.ok
  rwa [← form_slot,det_submatrix_equiv_self,← corner_form] at hh

def plan (i : Fin (n+m)) (A : Pack K (n+m) r) (b : Colors n) (x : Vec K m) :=
  setup A (flags b m) (raw n x) (Normalize.pack i r id (flags b m))

theorem plan_lists (i : Fin (n+m)) (h : (corner A b x).det ≠ 0) :
    Wood.Lists (plan i A b x).slots (plan i A b x).active :=
  Wood.enough i (anchor_small h)

theorem plan_eq (i : Fin (n+m)) (h : (corner A b x).det ≠ 0) :
    (plan i A b x).showA = frame (view A) b x := by
  have ht := setup_ok (Wood.enough i (anchor_small h)) h
  change _ = (corner A b x)⁻¹ * view A at ht
  rw [corner_form] at ht
  exact ht

namespace Board
variable {C : Board K (n+m) r}

structure Placed (C : Board K (n+m) r) : Prop where
  list : Wood.Lists C.slots C.active
  beta0 : ∀ j : Fin n, C.active (lo m j) = false → C.beta (lo m j) = 0
  unit : ∀ j, C.active j = true → ∀ i, C.crimson i j = (1:Sq K (n+m)) i j

theorem placed (i : Fin (n+m)) (h : (corner A b x).det ≠ 0) :
    Placed (plan i A b x) :=
  by
    refine ⟨plan_lists i h,?_,live_setup (Wood.enough i (anchor_small h)) h⟩
    intro j hj
    change flags b m (lo m j) = false at hj
    simp [plan,beta,setup,hj,raw]

def link (C : Board K (n+m) r) : Mat K r (n+m) := Wood.map C.slots C.active

theorem Placed.blue (hh : Placed C) (i : Fin m) (j : Fin n) :
    C.showA (hi n i) (lo m j,false) = (C.Z * C.link) (hi n i) (lo m j) := by
  change C.edge (hi n i) (lo m j) - C.beta (lo m j) * C.crimson (hi n i) (lo m j) = _
  have hne : hi n i ≠ lo m j := by
    intro h
    exact Sum.inr_ne_inl ((slot n m).injective (show slot n m (.inr i) = slot n m (.inl j) from h))
  cases hj : C.active (lo m j)
  · rw [edge_off hj,one_apply,ite_eq_right hne,link,Wood.map_false _ hj]
    -- Inactive blue columns at the interior have coefficient zero.
    rw [hh.beta0 j hj,zero_mul,sub_zero]
  · obtain ⟨k,hk,he⟩ := Wood.locate_ok _ (hh.list _ hj)
    rw [edge_on hk he hj,hh.unit _ hj,one_apply,ite_eq_right hne,mul_zero,sub_zero,
      link,Wood.map_true _ hk hj]

end Board

structure Lens (K : Type) [Field K] [DecidableEq K] (n r t : ℕ) where
  find : Mat K r n → Wt n → Sq K r × Wt r
  ok : ∀ A w, BasisFor A w (find A w).1 (find A w).2
  code : Build K (fun z : Mat K r n × Wt n => find z.1 z.2) t

variable (L : Lens K (n+m) r t)

def reach (X : Mat K (n+m) r) (Y : Mat K r (n+m)) (q : Wt n) : Wt m :=
  let W := L.find Y (zeros q m)
  tailV (focus (X*W.1) W.2)

theorem reach_le (X : Mat K (n+m) r) (Y : Mat K r (n+m)) (q : Wt n)
    (i : Fin m) (c : ℝ) :
    reach L X Y q i ≤ c ↔ 0 ≤ c ∧ ∀ j, (X*Y) (hi n i) (lo m j) ≠ 0 → q j ≤ c := by
  unfold reach tailV
  rw [(L.ok ..).focus]
  refine ⟨fun h => ⟨h.1,fun j hj => ?_⟩,fun h => ⟨h.1,fun j hj => ?_⟩⟩
  · simpa [zeros] using h.2 _ hj
  · obtain ⟨e,rfl⟩ := (slot n m).surjective j
    cases e with
    | inl j =>
      change zeros q m (lo m j) ≤ c
      simpa [zeros] using (show q j ≤ c from h.2 j hj)
    | inr j =>
      change zeros q m (hi n j) ≤ c
      simpa [zeros] using h.1

def see (C : Board K (n+m) r) (p : Price n) : Wt m :=
  fun i => max (reach L C.X C.Y (Board.rd p) i) (reach L C.Z C.link (Board.bl p) i)

theorem see_ok {C : Board K (n+m) r} (hh : C.Placed) (p : Price n) :
    see L C p = rates C.showA p := by
  funext i
  let H := fun e : Color (Fin n) => C.showA (hi n i) (beforeAt m e) ≠ 0
  unfold see rates
  rw [high_top _ _ (P:=H) (by intro e; simp [H,meet])]
  refine le_antisymm (max_le ((reach_le ..).mpr ?_) ((reach_le ..).mpr ?_)) ?_
  · exact ⟨top_nonneg ..,fun j hj => below_top (e:=(j,true)) (H:=H) hj p⟩
  · refine ⟨top_nonneg ..,fun j hj => below_top (e:=(j,false)) (H:=H) ?_ p⟩
    change C.showA (hi n i) (lo m j,false) ≠ 0
    rwa [hh.blue]
  · have h₁ := (reach_le ..).mp (le_max_left (reach L C.X C.Y (Board.rd p) i)
        (reach L C.Z C.link (Board.bl p) i))
    have h₂ := (reach_le ..).mp (le_max_right (reach L C.X C.Y (Board.rd p) i)
        (reach L C.Z C.link (Board.bl p) i))
    apply top_le h₁.1
    rintro ⟨j,_|_⟩ he
    · change C.showA (hi n i) (lo m j,false) ≠ 0 at he
      rw [hh.blue] at he
      exact h₂.2 j he
    · exact h₁.2 j he

end WLMI.Skin
end
