import WLMI.Tensors.Telescoping

/-! # Costs of both orientations of the telescoping map -/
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

def dim (a c : ℕ) := a+1+c*(c+1)
def price (a c : ℕ) := spanCost (dim a c) 20

theorem flag_cost (p : Prop) [Decidable p] :
    Ready (if p then (1:R K l) else 0) 2 := by split; exact .one; exact .zero

theorem gate_cost (i : Row a b c) (j : Out a b d c) : Ready (gate d i j : R K l) 20 := by
  rcases j with ⟨e,p⟩|p
  · exact ((ready_delta _ _).mul ((flag_cost _).sub (flag_cost _))).mono (by decide)
  · exact (ready_delta _ _).mono (by decide)

theorem feed_cost (i : Col b c) (j : Inp a b d c) : Ready (feed a d i j : R K l) 20 := by
  rcases j with ⟨e,p⟩|p
  · exact (((ready_delta _ _).mul (ready_delta _ _)).sub
      ((ready_delta _ _).mul (ready_delta _ _))).mono (by decide)
  · exact ((ready_delta _ _).mul (ready_delta _ _)).mono (by decide)

theorem sizes (hc : c=a+b+d+2) :
    count (Unit × Fin (a+1)) = count (Fin (a+1)) ∧
    count (Row a b c) = count (Out a b d c) ∧ count (Col b c) = count (Inp a b d c) ∧
    count (Unit × Fin (a+1)) ≤ dim a c ∧ count (Row a b c) ≤ dim a c ∧
    count (Col b c) ≤ dim a c := by
  simp only [count,Row,Col,Out,Inp,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,
    Fintype.card_unit,one_mul,dim]
  refine ⟨trivial,?_,?_,by omega,?_,?_⟩
  · rw [hc]; ring
  · rw [hc]; ring
  · exact le_trans (Nat.mul_le_mul_left _ (by omega : a+(b+1)+1 ≤ c+1)) (by omega)
  · exact le_trans (Nat.mul_le_mul_left _ (by omega : b+1+1 ≤ c+1)) (by omega)

theorem charge (hc : c=a+b+d+2) (r : Bool) :
    Rel (shape (orient r (word a b c : Tri (R K l))))
      (shape (orient r (folded a b d c))) (price a c) (price a c) ∧
    Rel (shape (orient r (word a b c : Tri (R K l)).flip))
      (shape (orient r (folded a b d c).flip)) (price a c) (price a c) := by
  obtain ⟨x,y,z,p,q,s⟩ := sizes hc
  have u := x.ge.trans p
  have v := y.ge.trans q
  have w := z.ge.trans s
  have h := transform (a:=a) (b:=b) (c:=c) (d:=d) (F:=R K l)
  have f : ∀ (i : Unit × Fin (a+1)) (j : Fin (a+1)), Ready (delta i.2 j : R K l) 20 :=
    fun i j => (ready_delta ..).mono (by decide)
  cases r
  · exact ⟨broad h x.ge p q s v w f gate_cost feed_cost,
      broad h.flip x.ge p s q w v f feed_cost gate_cost⟩
  · exact ⟨broad h.rev y.ge q p s u w gate_cost f feed_cost,
      broad h.flip.rev z.ge s p q u v feed_cost f gate_cost⟩

theorem word_eq (r : Bool) :
    shape (orient r (word a b c : Tri F)) =
      shared r c * shape (orient r (ordinary a (b+1))) := by
  cases r
  · exact congrArg (· * shape (ordinary a (b+1) : Tri F))
      (sharedX_eq (I:=Fin c) (Fintype.card_fin _))
  · exact congrArg (· * shape (ordinary a (b+1) : Tri F).rev)
      (sharedY_eq (I:=Fin c) (Fintype.card_fin _))

theorem word_turn (r : Bool) :
    shape (orient r (word a b c : Tri F).flip) =
      shared r c * shape (orient r (middle a (b+1))) := by
  have f : (sharedX (Fin c) : Tri F).flip.Iso (sharedX (Fin c)) := by
    refine ⟨Equiv.refl _,Equiv.refl _,Equiv.refl _,fun _ y z => ?_⟩
    change (delta z y : F) = delta y z
    by_cases h : z = y
    · rw [h]
    · rw [delta_ne h,delta_ne (Ne.symm h)]
  cases r
  · exact (congr_shape (f.box (Tri.Iso.refl (middle a (b+1))))).trans
      (congrArg (· * shape (middle a (b+1) : Tri F))
        (sharedX_eq (I:=Fin c) (Fintype.card_fin _)))
  · exact (congr_shape (f.box (Tri.Iso.refl (middle a (b+1)))).rev).trans
      (congrArg (· * shape (middle a (b+1) : Tri F).rev)
        (sharedY_eq (I:=Fin c) (Fintype.card_fin _)))

end Pack
end WLMI.Weave
end

/-! # Charged packings for shrinking the large and the small axes -/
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

def result (r : Bool) (a b d : ℕ) : Shape ℤ :=
  shape (orient r (ordinary a b)) * shape (orient r (middle a d))

theorem squeeze (hc : c=a+b+d+2) (r : Bool) (hr : r = true → d=a+b) :
    Split r (@Option.isSome (Fin (c+1)))
      (result r a (b+1) (d+1) * shared r (c^2))
      (result r a b d) (budget (price a c) 1) := by
  intro l _ K _ _
  have hc' : c=a+d+b+2 := by omega
  refine ⟨_,_,_,⟨joinStair (wedge hc) (wedge hc')⟩,?_,?_,?_⟩
  · have p := (charge (K:=K) (l:=l) hc r).1
    have q := (charge (K:=K) (l:=l) hc' r).2
    rw [word_eq] at p
    rw [word_turn] at q
    rw [result,lift_mul,lift_mul,lift_shared,lift_ordinary,lift_middle,
      shared_mul_square]
    convert p.twin q 1 using 1
    · ac_rfl
    · rfl
  · rw [result,lift_mul,lift_ordinary,lift_middle]
  · cases r
    · change (shape (ordinary a b : Tri ℤ)*shape (middle a d)).size*1 ≤
        (shape (folded a b d c : Tri (R K l))*shape (folded a d b c).flip).size
      rw [mul_one,Shape.size_mul,Shape.size_mul]
      exact le_rfl
    · have he := hr rfl
      rw [result,Shape.size_mul,Shape.size_mul]
      change count (Fin (a+b+1))*count (Fin (d+1))*
          (count (Option (Fin (c+1)))^2) ≤ count (Out a b d c)*count (Inp a d b c)
      simp only [count,Out,Inp,Fintype.card_sum,Fintype.card_prod,Fintype.card_option,
        Fintype.card_fin,he]
      ring_nf; omega
where
  shared_mul_square {K : Type} [Field K] [DecidableEq K] {l : ℕ} : shared (F:=R K l) r (c^2) = shared r c * shared r c := by
    rw [← shared_pow r (NeZero.pos c),pow_two]

end Pack

end WLMI.Weave
end

/-! # Five local summands for the auxiliary product

Here the long coordinate has alphabet size five and all five summands
are retained. This variant loses a polynomial in the word length.
-/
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

abbrev Line := Option (Bool × Bool)
abbrev Leg := Option Bool × Bool
abbrev Face := Bool × Bool

def xx (t : Fin 5) (x : Line) : ℤ :=
  match t.val with
  | 0 => if x = none then -1 else 0
  | 1 => if x = none ∨ x = some (false,false) then 1 else 0
  | 2 => if x = none ∨ x = some (true,false) then 1 else 0
  | 3 => if x = none ∨ x = some (false,true) then 1 else 0
  | _ => if x = none ∨ x = some (true,true) then 1 else 0

def yy (t : Fin 5) (x : Leg) : ℤ :=
  match t.val with
  | 0 => if x = (some false,false) ∨ x = (some true,false) then 1 else 0
  | 1 => if x = (some false,false) ∨ x = (none,false) then 1 else 0
  | 2 => if x = (some true,false) then 1 else 0
  | 3 => if x = (some false,false) then 1 else if x = (none,true) then -1 else 0
  | _ => if x = (some true,false) ∨ x = (none,true) then 1 else 0

def zz (t : Fin 5) (x : Face) : ℤ :=
  match t.val with
  | 0 => if x = (false,false) ∨ x = (true,false) then 1 else 0
  | 1 => if x = (false,false) then 1 else 0
  | 2 => if x = (false,false) then 1 else if x = (false,true) then -1 else 0
  | 3 => if x = (true,false) then 1 else 0
  | _ => if x = (true,false) ∨ x = (false,true) then 1 else 0

def triple (x : Line) (y : Leg) (z : Face) (i : Fin 5) := xx i x * yy i y * zz i z
def entry (x : Line) (y : Leg) (z : Face) :=
  let f := triple x y z
  f 0 + (f 1 + (f 2 + (f 3 + f 4)))

def symb (x : Line) := x.map Prod.fst
def bit (x : Line) := (x.map Prod.snd).getD false

set_option maxHeartbeats 2000000 in
theorem local_rule : ∀ (x : Line) (y : Leg) (z : Face), entry x y z ≠ 0 →
    (y.1.isSome = true → (symb x).isSome = true) ∧
    ((symb x).isSome = y.1.isSome →
      symb x = y.1 ∧ (y.2 = true → z.2 = true) ∧
      (y.2 = z.2 → bit x = z.1 ∧ entry x y z = 1)) := by decide +kernel

theorem local_unit : ∀ (x : Line) (v : Bool), (v=true → symb x = none) →
    entry x (symb x,v) (bit x,v) = 1 := by decide +kernel

theorem small_x : ∀ i j, xx i j=0 ∨ xx i j=1 ∨ xx i j= -1 := by decide +kernel
theorem small_y : ∀ i j, yy i j=0 ∨ yy i j=1 ∨ yy i j= -1 := by decide +kernel
theorem small_z : ∀ i j, zz i j=0 ∨ zz i j=1 ∨ zz i j= -1 := by decide +kernel

theorem five_sum (x : Line) (y : Leg) (z : Face) :
    (entry x y z : F) = ∑ i, (xx i x : F) * yy i y * zz i z := by
  simp [entry,triple,Fin.sum_univ_succ]

end Aux
end WLMI.Weave
end

/-! # Simultaneous colorings of a family of finite sets -/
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

open LV
theorem half_lack (hc : 1 ≤ c) : 2*(c-1)^c ≤ c^c := by
  by_cases he : c=1
  · subst c; decide
  have e : (0:ℚ) < c-1 := by
    have : (2:ℚ) ≤ c := by exact_mod_cast (show 2 ≤ c by omega)
    linarith
  have h : (2:ℚ) ≤ ((c:ℚ)/(c-1))^c := by
    rw [show (c:ℚ)/(c-1)=1+1/(c-1) by field_simp; ring]
    exact le_trans (by field_simp; linarith)
      (one_add_mul_le_pow (by linarith [show (0:ℚ) ≤ 1/(c-1) by positivity]) c)
  rw [div_pow,le_div_iff₀ (by positivity)] at h
  have heq : (2:ℚ)*(↑(c-1) : ℚ)^c ≤ (c:ℚ)^c := by rw [Nat.cast_sub hc,Nat.cast_one]; exact h
  exact_mod_cast heq

theorem lack (hc : 1 ≤ c) (hs : c*l ≤ n) : 2^l*(c-1)^n ≤ c^n := by
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hs
  rw [hu,pow_add,pow_add,pow_mul,pow_mul,← mul_assoc,← mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (half_lack hc) _)
    (Nat.pow_le_pow_left (Nat.sub_le _ _) _)

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

end Aux
end WLMI.Weave
end

/-!
# A bounded selector
Count the failed nonempty prefixes. This version is useful in a setup
routine whose total cost can be polynomial in every table dimension.
-/
noncomputable section
namespace WLMI.Weave.Spectrum
open Function Finset
open scoped Classical
variable {m n l c j k : ℕ} {J : Type} [Fintype J]

def first (m : ℕ) (P : ℕ → Prop) :=
  ∑ i ∈ range m, if ∀ j ∈ range (i+1), ¬ P j then 1 else 0

theorem first_exact {P : ℕ → Prop} (h : k < m) (hp : P k) (hn : ∀ i < k, ¬P i) :
    first m P = k := by
  have he (i : ℕ) : (∀ j ∈ range (i+1), ¬ P j) ↔ i < k := by
    simp only [mem_range]
    exact ⟨fun a => lt_of_not_ge (fun g => a k (by omega) hp),
      fun g j hj => hn j (by omega)⟩
  simp only [first,he,← sum_filter]
  rw [show (range m).filter (· < k) = range k from by ext i; simp; omega]
  simp

theorem first_spec {P : ℕ → Prop} (h : ∃ i < m, P i) : first m P < m ∧ P (first m P) := by
  let p := fun i => i < m ∧ P i
  have ht : ∃ i, p i := h
  rcases Nat.find_spec ht with ⟨hm,hp⟩
  rw [first_exact hm hp (fun i hi he => Nat.find_min ht hi ⟨by omega,he⟩)]
  exact ⟨hm,hp⟩

def best (m : ℕ) (f : ℕ → ℝ) := first m fun k => ∀ i ∈ range m, f k ≤ f i

theorem best_spec (h : 0 < m) (f : ℕ → ℝ) :
    best m f < m ∧ ∀ i ∈ range m, f (best m f) ≤ f i := by
  obtain ⟨i,hi,he⟩ := exists_min_image (range m) f (nonempty_range_iff.mpr h.ne')
  exact first_spec ⟨i,mem_range.mp hi,he⟩

theorem best_le (h : 0 < m) (f : ℕ → ℝ) (t : ℝ)
    (he : ∑ i ∈ range m, f i ≤ m*t) : f (best m f) ≤ t := by
  have hm := sum_le_sum (best_spec h f).2
  rw [sum_const,card_range,nsmul_eq_mul] at hm
  exact le_of_mul_le_mul_left (hm.trans he) (by positivity : (0:ℝ) < m)

end WLMI.Weave.Spectrum
end

/-!
# Conditional probability of missing a prescribed color

The setup uses real scalar arithmetic. No tables are encoded in an integer.
The factor for an uncolored position is the probability of choosing a
different color at that position.
-/
noncomputable section
namespace WLMI.Weave.Spectrum
open Function Finset
open scoped Classical
variable {m n l c j k : ℕ} {J : Type} [Fintype J]

def miss (c : ℕ) : ℝ := ((c:ℝ)-1)/c

theorem miss_nonneg (hc : 1 ≤ c) : 0 ≤ miss c :=
  div_nonneg (sub_nonneg.mpr (by exact_mod_cast hc)) (Nat.cast_nonneg _)

theorem miss_pow (hc : 1 ≤ c) (hs : c*l ≤ m) : 2^l * miss c^m ≤ 1 := by
  have h : (2:ℝ)^l * ((c:ℝ)-1)^m ≤ (c:ℝ)^m := by
    have u : (2:ℝ)^l * ((↑(c-1)):ℝ)^m ≤ (c:ℝ)^m := by exact_mod_cast Aux.lack hc hs
    rwa [Nat.cast_sub hc,Nat.cast_one] at u
  unfold miss
  rw [div_pow,← mul_div_assoc,div_le_iff₀ (by have : 0 < c := hc; positivity),one_mul]
  exact h

abbrev Board (m : ℕ) := Fin m → ℕ
def place (a : Board m) (i d : ℕ) : Board m :=
  fun j => if j.val = i then d else a j

def factor (c i k : ℕ) (a : Board m) (x : Fin m) : ℝ :=
  if x.val < i then (if a x = k then 0 else 1) else miss c

def chance (c i k : ℕ) (a : Board m) (s : Finset (Fin m)) :=
  ∏ x ∈ s, factor c i k a x

theorem nonneg (hc : 1 ≤ c) (i k : ℕ) (a : Board m) (s : Finset (Fin m)) :
    0 ≤ chance c i k a s := by
  apply prod_nonneg
  intro x _
  unfold factor; split_ifs <;> first | exact miss_nonneg hc | norm_num

theorem next_other (x : Fin m) (h : x.val ≠ j) (a : Board m) (d : ℕ) :
    factor c (j+1) k (place a j d) x = factor c j k a x := by
  simp only [factor,place,h,ite_false,show x.val < j+1 ↔ x.val < j by omega]

theorem sum_miss (hc : 1 ≤ c) (hk : k ∈ range c) :
    ∑ d ∈ range c, (if d = k then (0:ℝ) else 1) = c * miss c := by
  have hp : (c:ℝ) ≠ 0 := by have : 0 < c := hc; positivity
  rw [show (∑ d ∈ range c, (if d = k then (0:ℝ) else 1)) =
      ∑ d ∈ range c, ((1:ℝ) - if d = k then 1 else 0) from by
    apply sum_congr rfl; intro d _; split <;> simp]
  simp [sum_sub_distrib,hk,miss,mul_div_cancel₀ _ hp]

theorem one_change (hc : 1 ≤ c) (hk : k ∈ range c) (hj : j < m) (a : Board m)
    (s : Finset (Fin m)) :
    ∑ d ∈ range c, chance c (j+1) k (place a j d) s = c * chance c j k a s := by
  let x : Fin m := ⟨j,hj⟩
  have step (r : Finset (Fin m)) (hx : x ∉ r) (d : ℕ) :
      chance c (j+1) k (place a j d) r = chance c j k a r := by
    refine prod_congr rfl fun i hi => next_other _ ?_ _ _
    exact fun e => hx ((Fin.ext (show i.val = x.val from e)) ▸ hi)
  by_cases h : x ∈ s
  · have e (i : ℕ) (z : Board m) :
        chance c i k z s = factor c i k z x * chance c i k z (s.erase x) :=
      (mul_prod_erase s _ h).symm
    have u (d : ℕ) : factor c (j+1) k (place a j d) x =
        (if d = k then (0:ℝ) else 1) := by simp [factor,place,x]
    have v : factor c j k a x = miss c := by simp [factor,x]
    simp only [e,u,v,step (s.erase x) (notMem_erase _ _),← sum_mul,sum_miss hc hk,mul_assoc]
  · simp only [step s h,sum_const,card_range,nsmul_eq_mul]

end WLMI.Weave.Spectrum
end

/-! # Derandomization by a single forward sweep -/
noncomputable section
namespace WLMI.Weave.Spectrum
open Function Finset
open scoped Classical
variable {m n l c j k : ℕ} {J : Type} [Fintype J]

variable (S : J → Finset (Fin m))

def risk (c i : ℕ) (a : Board m) : ℝ :=
  ∑ z : J, ∑ k ∈ range c, chance c i k a (S z)

def next (c i : ℕ) (a : Board m) :=
  place a i (best c fun d => risk S c (i+1) (place a i d))

def sweep (c : ℕ) : ℕ → Board m
  | 0 => fun _ => 0
  | i+1 => next S c i (sweep c i)

theorem improve (hc : 1 ≤ c) (hj : j < m) (a : Board m) :
    risk S c (j+1) (next S c j a) ≤ risk S c j a := by
  apply best_le hc (fun d => risk S c (j+1) (place a j d))
  unfold risk
  rw [sum_comm,mul_sum]
  refine le_of_eq (sum_congr rfl fun z _ => ?_)
  rw [sum_comm,mul_sum]
  exact sum_congr rfl fun k hk => one_change hc hk hj a (S z)

theorem risk_start (hc : 1 ≤ c) (hs : ∀ z, c*l ≤ #(S z)) (ht : Fintype.card J * c < 2^l)
    (a : Board m) : risk S c 0 a < 1 := by
  have h (z : J) (k : ℕ) : 2^l * chance c 0 k a (S z) ≤ 1 := by
    simpa [chance,factor] using miss_pow hc (hs z)
  have he : 2^l * risk S c 0 a ≤ ∑ _ : J, ∑ _ ∈ range c, (1:ℝ) := by
    unfold risk
    rw [mul_sum]
    apply sum_le_sum; intro z _
    rw [mul_sum]
    exact sum_le_sum fun k _ => h z k
  apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ 2^l by positivity)
  refine he.trans_lt ?_
  simp only [sum_const,card_range,card_univ,nsmul_eq_mul,mul_one]
  exact_mod_cast ht

theorem good_sweep (hc : 1 ≤ c) (hs : ∀ z, c*l ≤ #(S z)) (ht : Fintype.card J * c < 2^l)
    (i : ℕ) (hi : i ≤ m) : risk S c i (sweep S c i) < 1 ∧ ∀ x, sweep S c i x < c := by
  induction i with
  | zero => exact ⟨risk_start S hc hs ht _,fun _ => hc⟩
  | succ i ih =>
    obtain ⟨he,hf⟩ := ih (by omega)
    rw [sweep]
    refine ⟨(improve S hc hi _).trans_lt he,fun x => ?_⟩
    unfold next place
    split
    · exact (best_spec hc _).1
    · exact hf x

theorem hits (hc : 1 ≤ c) (hs : ∀ z, c*l ≤ #(S z)) (ht : Fintype.card J * c < 2^l)
    (z : J) (k : Fin c) : ∃ x ∈ S z, sweep S c m x = k.val := by
  have h := (good_sweep S hc hs ht m le_rfl).1
  by_contra! hx
  have he : chance c m k (sweep S c m) (S z) = 1 := by
    exact prod_eq_one fun i hi => by simp [factor,i.isLt,hx i hi]
  apply h.not_ge
  rw [← he]
  unfold risk
  apply le_trans (single_le_sum (f:=fun i => chance c m i (sweep S c m) (S z))
    (fun _ _ => nonneg hc ..) (mem_range.mpr k.isLt))
  exact single_le_sum (f:=fun u => ∑ i ∈ range c, chance c m i (sweep S c m) (S u))
    (fun _ _ => sum_nonneg fun _ _ => nonneg hc ..) (mem_univ z)

end WLMI.Weave.Spectrum
end
