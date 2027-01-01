import WLMI.Tensors.Corner

/-! # Ordinary and middle polynomial products

Arguments a, b and d in this group of files denote degrees, so that
each coefficient array has one extra position.
-/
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

abbrev ordinary (a b : ℕ) : Tri F :=
  tri fun (x : Fin (a+1)) (y : Fin (a+b+1)) (z : Fin (b+1)) =>
    delta y.val (x.val+z.val)

abbrev middle (a d : ℕ) : Tri F := (ordinary a d).flip

def O (a b : ℕ) : Shape ℤ := shape (ordinary a b).rev
def Mid (a d : ℕ) : Shape ℤ := shape (middle a d).rev

def right (a b : ℕ) := O a b * Mid a (a+b)
def left (a b : ℕ) := O a b * (Mid b (a+b)).flip

theorem sym_delta (x y z : ℕ) : (delta (F:=F) x (y+z)) = delta x (z+y) :=
  by rw [add_comm]

theorem O_flip (a b : ℕ) : (O a b).flip = O b a := by
  apply congr_shape
  refine ⟨finCongr (show a+b+1=b+a+1 by omega),Equiv.refl _,Equiv.refl _,?_⟩
  exact fun i j k => sym_delta _ _ _

theorem mid_iso (a b : ℕ) :
    (middle a b : Tri F).Iso (middle b a).rev := by
  refine ⟨Equiv.refl _,Equiv.refl _,finCongr (show a+b+1=b+a+1 by omega),?_⟩
  exact fun i j k => sym_delta _ _ _

theorem left_right (a b : ℕ) : (right a b).flip = left b a := by
  rw [right,left,Shape.flip_mul,O_flip,add_comm a b]

theorem lift_ordinary (a b : ℕ) (r : Bool) :
    lift (shape (orient r (ordinary a b))) F = shape (orient r (ordinary a b)) := by
  cases r <;> apply congr_shape <;> exact ⟨Equiv.refl _,Equiv.refl _,Equiv.refl _,
    fun _ _ _ => cast_delta ..⟩

theorem lift_middle (a b : ℕ) (r : Bool) :
    lift (shape (orient r (middle a b))) F = shape (orient r (middle a b)) := by
  cases r <;> apply congr_shape <;> exact ⟨Equiv.refl _,Equiv.refl _,Equiv.refl _,
    fun _ _ _ => cast_delta ..⟩

@[simp] theorem lift_O (a b : ℕ) :
    lift (O a b) F = shape (ordinary a b).rev := lift_ordinary _ _ true
@[simp] theorem lift_Mid (a b : ℕ) :
    lift (Mid a b) F = shape (middle a b).rev := lift_middle _ _ true

theorem O_size (a b : ℕ) : (O a b).size = a+b+1 := Fintype.card_fin _
theorem Mid_size (a b : ℕ) : (Mid a b).size = b+1 := Fintype.card_fin _

theorem ordinary_zero (F : Type*) [CommRing F] :
    (ordinary 0 0 : Tri F).rev.Iso (Tri.unit F) := by
  refine ⟨Equiv.ofUnique (Fin 1) Unit,Equiv.ofUnique (Fin 1) Unit,Equiv.ofUnique (Fin 1) Unit,fun i j k => ?_⟩
  change (delta i.val (j.val+k.val) : F) = 1
  have hi : i.val = 0 := by omega
  have hj : j.val = 0 := by omega
  have hk : k.val = 0 := by omega
  rw [hi,hj,hk,zero_add,delta_self]

@[simp] theorem right_zero : right 0 0 = 1 := by
  have h : O 0 0 = 1 := congr_shape (ordinary_zero _)
  have k : Mid 0 0 = 1 := by
    apply congr_shape
    refine ⟨Equiv.ofUnique (Fin 1) Unit,Equiv.ofUnique (Fin 1) Unit,Equiv.ofUnique (Fin 1) Unit,fun i j k => ?_⟩
    change (delta k.val (j.val+i.val) : ℤ) = 1
    rw [show k.val = j.val+i.val by omega,delta_self]
  change O 0 0 * Mid 0 0 = 1
  rw [h,k,mul_one]

@[simp] theorem left_zero : left 0 0 = 1 := by
  rw [← left_right,right_zero]; rfl

end WLMI.Weave
end

/-! # Two triangular blocks from one interpolation grid -/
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
namespace Start
abbrev small (a b : ℕ) := a+b+1
abbrev many (a b : ℕ) := 2 * small a b
abbrev Row (a b : ℕ) := Fin (small a b) ⊕ Fin (small a b)
abbrev Col (a b : ℕ) := Fin (b+1) ⊕ Fin (small a (a+b))

variable (G : Grid K l (many a b))

def top (a b : ℕ) : Fin (many a b) := ⟨many a b - 1,by unfold many small; omega⟩
def first (x : Fin (small a b)) : Fin (many a b) := ⟨x.val,by unfold many; omega⟩
def second (x : Fin (small a (a+b))) : Fin (many a b) :=
  ⟨x.val,by unfold many small; omega⟩

def row (i : Fin (many a b)) : Row a b → R K l
  | .inl u => G.coef (first u) i
  | .inr v => G.coef (top a b) i * G.tone i ^ v.val

def col (i : Fin (many a b)) : Col a b → R K l
  | .inl v => G.tone i ^ v.val
  | .inr u => G.coef (second u) i * fun s => (G.coef (top a b) i s)⁻¹

abbrev two : Tri (R K l) :=
  tri fun (x : Fin (a+1)) (y : Row a b) (z : Col a b) =>
    ∑ i, row G i y * G.tone i ^ x.val * col G i z

theorem regular (u : Fin (a+1)) (v : Fin (small a b)) (w : Fin (b+1)) :
    (two G).val u (.inl v) (.inl w) = delta v.val (u.val+w.val) := by
  change ∑ i, G.coef (first v) i * G.tone i ^ u.val * G.tone i ^ w.val = _
  simp_rw [mul_assoc,← pow_add]
  exact G.monomial (first v) _ (by unfold many small; omega)

theorem short (u : Fin (a+1)) (v : Fin (small a b)) (w : Fin (small a (a+b))) :
    (two G).val u (.inr v) (.inr w) = delta w.val (u.val+v.val) := by
  apply Eq.trans _ (G.monomial (second w) (u.val+v.val) (by unfold many small; omega))
  dsimp only [two,tri]
  refine sum_congr rfl fun i _ => ?_
  change G.coef (top a b) i * G.tone i ^ v.val * G.tone i ^ u.val *
    (G.coef (second w) i * (fun s => (G.coef (top a b) i s)⁻¹ : R K l)) = _
  have h : G.coef (top a b) i * (fun s => (G.coef (top a b) i s)⁻¹ : R K l) = 1 := by
    ext s
    exact mul_inv_cancel₀ (G.lead (top a b) (by unfold top; dsimp; unfold many small; omega) i s)
  rw [pow_add]
  conv_rhs => rw [← one_mul (G.coef _ _),← h]
  ring

theorem error_zero (u : Fin (a+1)) (v : Fin (small a b)) (w : Fin (b+1)) :
    (two G).val u (.inr v) (.inl w) = 0 := by
  change ∑ i, G.coef (top a b) i * G.tone i ^ v.val * G.tone i ^ u.val *
    G.tone i ^ w.val = _
  simp_rw [mul_assoc,← pow_add]
  rw [G.monomial (top a b) _ (by unfold many small; omega),delta_ne]
  unfold top; dsimp; unfold many small; omega

def corner : Corner Unit (two G) (ordinary a b) (middle a (a+b)) :=
  ⟨Equiv.refl _,fun _ => Sum.inl,fun _ => Sum.inl,Equiv.refl _,Sum.inr,Sum.inr,
   fun i j u v w => by rw [Subsingleton.elim i j,delta_self,one_mul]; exact regular G u v w,
   short G,fun _ => error_zero G⟩

end Start
end WLMI.Weave
end

/-! # The first arrow of the polynomial-product schedule -/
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

def budget (p q : ℕ) := 2*p*p+2*p+q

theorem Rel.twin {P Q S T : Shape (R K l)}
    (h : Rel P Q t t) (g : Rel S T t t) (n : ℕ) :
    Rel (P*S) (Q*T) (budget t n) (budget t n) :=
  (h.mul g).mono (by unfold budget; omega) (by unfold budget; omega)

namespace Start
variable (G : Grid K l (many a b))

def price (n : ℕ) := spanCost n (2*area n+5)

theorem rowSize (a b : ℕ) : count (Row a b) = many a b := by
  simp [count,Row,many,two_mul]
theorem colSize (a b : ℕ) : count (Col a b) = many a b := by
  simp [count,Col,many,small]; omega

theorem pay :
    Rel (D (many a b)) (shape (two G).rev) (price (many a b)) (price (many a b)) := by
  rw [← diagonal_eq (I:=Fin (many a b)) (Fintype.card_fin _)]
  have m : Tri.Maps (diagonal (Fin (many a b))) (two G).rev
      (Matrix.of (row G)) (Matrix.of fun i u => G.tone i ^ u.val) (Matrix.of (col G)) :=
    Tri.Maps.diag (fun _ _ _ => rfl)
  apply broad m
  · exact (rowSize a b).le.trans (Fintype.card_fin _).ge
  · exact (Fintype.card_fin _).le
  · exact (Fintype.card_fin _).le
  · exact (Fintype.card_fin _).le
  · change count (Fin (a+1)) ≤ many a b
    rw [count,Fintype.card_fin]; unfold many small; omega
  · exact (colSize ..).le
  · rintro i (u|v)
    · exact (G.cost (first u) i).mono (by omega)
    · exact ((G.cost _ _).mul (G.fast i v.val (by unfold many; omega))).mono (by omega)
  · intro i j
    exact (G.fast i j.val (by unfold many small; omega)).mono (by omega)
  · rintro i (u|v)
    · exact (G.fast i u.val (by unfold many small; omega)).mono (by omega)
    · exact ((G.cost (second v) i).mul (G.cost (top a b) i).inv).mono (by omega)

theorem step (a b : ℕ) :
    Split true (@id Bool) (D ((many a b)^2)) (right a b)
      (budget (price (many a b)) (many a b)) := by
  intro l hl K _ _
  obtain ⟨G⟩ := grid (K:=K) (n:=many a b) (by unfold many small; omega)
    (show many a b ≤ 2^l by unfold budget at hl; omega)
  refine ⟨fun _ => two G,ordinary a b,middle a (a+b),⟨pairStair (corner G)⟩,?_,?_,?_⟩
  · rw [lift_D,pow_two,D_mul (by unfold many small; omega) (by unfold many small; omega)]
    exact (pay G).twin (pay G) _
  · rw [right,lift_mul,lift_O,lift_Mid]; rfl
  · have hs := (pay G).size
    have hx : (shape (two G).rev).size = many a b := rowSize ..
    change (right a b).size * (count Bool ^ 2) ≤
      (shape (two G).rev * shape (two G).rev).size
    rw [Shape.size_mul,hx,right,Shape.size_mul,O_size,Mid_size,count,Fintype.card_bool]
    unfold many small; ring_nf; omega

end Start

end WLMI.Weave
end

/-! # The telescoping packing with an independent middle length -/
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

namespace Pack
variable [NeZero c]

abbrev word (a b c : ℕ) [NeZero c] :=
  (sharedX (Fin c) : Tri F).box (ordinary a (b+1))

abbrev Row (a b c : ℕ) := Fin c × Fin (a+(b+1)+1)
abbrev Col (b c : ℕ) := Fin c × Fin (b+1+1)
abbrev Out (a b d c : ℕ) := (Fin (c+1) × Fin (a+b+1)) ⊕ Fin (d+1)
abbrev Inp (a b d c : ℕ) := (Fin (c+1) × Fin (b+1)) ⊕ Fin (a+d+1)

def plus (x : Fin (a+1)) (z : Fin (b+1+1)) : Fin (a+(b+1)+1) :=
  ⟨x.val+z.val,by omega⟩

theorem evaluate (x : Fin (a+1)) (y : Row a b c → F) (z : Col b c → F) :
    (word a b c).eval (fun i => delta i.2 x) y z =
    ∑ j, ∑ k, y (j,plus x k) * z (j,k) := by
  simp only [Tri.eval,word,Tri.box,sharedX,ordinary,tri,Fintype.sum_prod_type,
    Fintype.sum_unique]
  rw [sum_eq_single x]
  · simp only [delta_self,mul_one]
    apply sum_congr rfl
    intro j _
    rw [sum_comm]
    rw [sum_eq_single j]
    · rw [sum_comm]
      apply sum_congr rfl
      intro k _
      rw [sum_eq_single (plus x k)]
      · simp [plus]
      · intro r _ hr; simp [delta_ne (show r.val ≠ x.val+k.val from fun h => hr (Fin.ext h))]
      · simp
    · intro i _ hi; simp [delta_ne (Ne.symm hi)]
    · simp
  · intro i _ hi; simp [delta_ne hi]
  · simp

def gate (d : ℕ) (j : Row a b c) : Out a b d c → F
  | .inl (i,p) =>
      delta (j.1.val+j.2.val) (i.val+p.val) *
        ((if i.val+p.val < a+b+1 then 1 else 0) - (if j.1.val < i.val then 1 else 0))
  | .inr p => delta (j.1.val+j.2.val+p.val+1) c

def feed (a d : ℕ) (j : Col b c) : Inp a b d c → F
  | .inl (i,p) => delta j.1.val i.val * delta j.2 p.castSucc -
                   delta (j.1.val+1) i.val * delta j.2 p.succ
  | .inr p => delta (j.1.val+p.val) (a+d) * delta j.2 (Fin.last (b+1))

def value (x : Fin (a+1)) (y : Row a b c → F) (z : Inp a b d c) :=
  ∑ j, ∑ k, y (j,plus x k) * feed a d (j,k) z

abbrev folded (a b d c : ℕ) [NeZero c] : Tri F :=
  tri fun (x : Fin (a+1)) (y : Out a b d c) (z : Inp a b d c) =>
    value x (fun j => gate d j y) z

theorem transform :
    Tri.Maps (word a b c : Tri F) (folded a b d c)
      (Matrix.of (fun i x => delta i.2 x)) (Matrix.of (gate d)) (Matrix.of (feed a d)) :=
  fun x y z => (evaluate x (fun j => gate d j y) (fun j => feed a d j z)).symm

theorem at_label (i : Fin (c+1)) (p : Fin (b+1)) (x : Fin (a+1)) (y : Row a b c → F) :
    value x y (Sum.inl (i,p) : Inp a b d c) =
      ∑ j : Fin c, (y (j,plus x p.castSucc)*delta j.val i.val -
        y (j,plus x p.succ)*delta (j.val+1) i.val) := by
  apply sum_congr rfl; intro j _
  simp only [feed,mul_sub,← mul_assoc,Finset.sum_sub_distrib]
  rw [sum_delta,sum_delta]

theorem at_mid (p : Fin (a+d+1)) (x : Fin (a+1)) (y : Row a b c → F) :
    value x y (Sum.inr p : Inp a b d c) =
      ∑ j : Fin c, y (j,plus x (Fin.last (b+1)))*delta (j.val+p.val) (a+d) := by
  apply sum_congr rfl; intro j _
  simp only [feed,← mul_assoc]
  rw [sum_delta]

end Pack
end WLMI.Weave
end

/-! # Reading the coefficients after the shifted products cancel -/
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
namespace Pack
variable [NeZero c]

theorem here (i : Fin (c+1)) (u : Fin c → F) :
    (∑ j, u j*delta j.val i.val) = if h : i.val<c then u ⟨i.val,h⟩ else 0 := by
  split
  · next h =>
    rw [sum_eq_single (⟨i.val,h⟩ : Fin c)]
    · simp
    · intro j _ hj; simp [delta_ne (show j.val ≠ i.val from fun he => hj (Fin.ext he))]
    · simp
  · apply sum_eq_zero; intro j _; simp [delta_ne (show j.val ≠ i.val by omega)]

theorem prev (i : Fin (c+1)) (u : Fin c → F) :
    (∑ j, u j*delta (j.val+1) i.val) =
    if h : 0 < i.val then u ⟨i.val-1,by omega⟩ else 0 := by
  split
  · next h =>
    let w : Fin c := ⟨i.val-1,by omega⟩
    have e : w.val+1=i.val := Nat.sub_add_cancel h
    rw [sum_eq_single w]
    · rw [e,delta_self,mul_one]
    · intro j _ hj; simp [delta_ne (show j.val+1 ≠ i.val from fun he =>
        hj (Fin.ext (Nat.add_right_cancel (he.trans e.symm))))]
    · simp
  · apply sum_eq_zero; intro j _; simp [delta_ne (show j.val+1 ≠ i.val by omega)]

theorem label_form (x : Fin (a+1)) (p : Fin (b+1)) (j : Fin (c+1)) (y : Out a b d c) :
    (folded a b d c : Tri F).val x y (.inl (j,p)) =
      (if h : j.val < c then gate d (⟨j.val,h⟩,plus x p.castSucc) y else 0)
      - (if h : 0 < j.val then gate d (⟨j.val-1,by omega⟩,plus x p.succ) y else 0) := by
  change value x (fun r => gate d r y) (Sum.inl (j,p)) = _
  rw [at_label,Finset.sum_sub_distrib,here,prev]

theorem two_steps (i j : Fin (c+1)) (G s : ℕ)
    (hs : s ≤ c) (hl : G < j.val+s) (hh : j.val ≤ G) :
    ((if j.val < c then (if G < s then (1:F) else 0) - (if j.val < i.val then 1 else 0)
      else 0) - (if 0 < j.val then (if G < s then 1 else 0) -
        (if j.val-1 < i.val then 1 else 0) else 0)) = delta i j := by
  by_cases hij : i = j
  · rw [hij,delta_self]; split_ifs <;> first | omega | ring
  · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    rw [delta_ne hij]; split_ifs <;> first | omega | ring

theorem normal (hc : c=a+b+d+2) (i j : Fin (c+1)) (x : Fin (a+1))
    (y : Fin (a+b+1)) (p : Fin (b+1)) :
    (folded a b d c : Tri F).val x (.inl (i,y)) (.inl (j,p)) =
      delta i j * delta y.val (x.val+p.val) := by
  rw [label_form]
  simp only [gate,plus,Fin.val_castSucc,Fin.val_succ]
  by_cases h : j.val+(x.val+p.val) = i.val+y.val
  · have hv := two_steps (F:=F) i j (i.val+y.val) (a+b+1) (by omega) (by omega) (by omega)
    apply Eq.trans _ (hv.trans (show _ = delta i j * delta y.val (x.val+p.val) by
      by_cases e : i=j
      · rw [show y.val = x.val+p.val by omega,delta_self,mul_one]
      · rw [delta_ne e,zero_mul]))
    rw [h,delta_self]
    by_cases he : 0 < j.val
    · rw [dite_eq_left he,show j.val-1+(x.val+(p.val+1))=i.val+y.val by omega,delta_self,one_mul]
      simp [he]
    · simp [he]
  · rw [delta_ne h]
    by_cases hi : i = j
    · rw [delta_ne (show y.val ≠ x.val+p.val by omega),mul_zero]
      split_ifs <;> first | solve | simp | solve | simp [delta_ne (show j.val-1+(x.val+(p.val+1)) ≠ i.val+y.val by omega)]
    · rw [delta_ne hi,zero_mul]
      split_ifs <;> first | solve | simp | solve | simp [delta_ne (show j.val-1+(x.val+(p.val+1)) ≠ i.val+y.val by omega)]

theorem silent (hc : c=a+b+d+2) (j : Fin (c+1)) (x : Fin (a+1))
    (y : Fin (d+1)) (p : Fin (b+1)) :
    (folded a b d c : Tri F).val x (.inr y) (.inl (j,p)) = 0 := by
  rw [label_form]
  simp only [gate,plus,Fin.val_castSucc,Fin.val_succ]
  split_ifs
  · rw [show j.val-1+(x.val+(p.val+1))+y.val+1 = j.val+(x.val+p.val)+y.val+1 by omega, sub_self]
  · rw [delta_ne (by omega),sub_zero]
  · rw [delta_ne (by omega),sub_zero]
  · exact sub_self _

theorem middle_value (hc : c=a+b+d+2) (x : Fin (a+1)) (y : Fin (d+1))
    (p : Fin (a+d+1)) : (folded a b d c : Tri F).val x (.inr y) (.inr p) =
    delta p.val (x.val+y.val) := by
  change value x (fun r => gate d r (.inr y)) (Sum.inr p) = _
  rw [at_mid]
  let i : Fin c := ⟨a+d-p.val,by omega⟩
  have he : i.val + p.val = a+d := by unfold i; dsimp; omega
  rw [sum_eq_single i]
  · rw [he,delta_self,mul_one]
    simp only [gate,plus,Fin.val_last]
    by_cases h : p.val = x.val+y.val
    · rw [show i.val+(x.val+(b+1))+y.val+1=c by omega,h,delta_self,delta_self]
    · rw [delta_ne h,delta_ne (by omega)]
  · intro j _ hj
    have h : j.val+p.val ≠ a+d := fun h => hj (Fin.ext (Nat.add_right_cancel (h.trans he.symm)))
    rw [delta_ne h,mul_zero]
  · simp

def wedge (hc : c=a+b+d+2) :
    Corner (Fin (c+1)) (folded a b d c : Tri F) (ordinary a b) (middle a d) :=
  ⟨Equiv.refl _,fun i y => .inl (i,y),fun i z => .inl (i,z),Equiv.refl _,Sum.inr,Sum.inr,
    normal hc,middle_value hc,silent hc⟩

end Pack
end WLMI.Weave
end
