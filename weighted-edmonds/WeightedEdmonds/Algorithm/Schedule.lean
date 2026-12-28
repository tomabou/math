import WeightedEdmonds.Algorithm.Input

section
/-
A fixed-length schedule for the no-tie objective. All operand indices,
the number of rounds still to come, and the operation tags are input
size parameters. Only the signs of the digit commands depend on w.
-/

namespace RCost
open WScaling

variable {n h : ℕ} {k : Type} {f : Support n k} {u v : Weight n}
    {d : ℤ} {s : State n k}

def batch (e : Weight n) : List (Op n) :=
  [.twice] ++ (List.finRange n).map (fun i => .digit i (e i)) ++ [.cut]

def plan : ℕ → Weight n → List (Op n)
  | 0, _ => []
  | h+1, w => batch (bits h w) ++ plan h (next h w)

theorem batch_length (e : Weight n) : (batch e).length = n+2 := by
  simp [batch]

theorem plan_length (h : ℕ) (w : Weight n) :
    (plan h w).length = h * (n+2) := by
  induction h generalizing w with
  | zero => simp [plan]
  | succ h ih => rw [plan,List.length_append,batch_length,ih,Nat.succ_mul,Nat.add_comm]

def doubles : List (Op n) → ℕ
  | [] => 0
  | .twice :: tail => doubles tail + 1
  | .digit _ _ :: tail => doubles tail
  | .cut :: tail => doubles tail

theorem doubles_append (a b : List (Op n)) :
    doubles (a ++ b) = doubles a + doubles b := by
  induction a with
  | nil => simp [doubles]
  | cons op ops ih =>
    cases op <;> rw [List.cons_append,doubles,doubles,ih]
    omega

theorem doubles_digits (e : Weight n) (is : List (Fin n)) :
    doubles (is.map (fun i => .digit i (e i))) = 0 := by
  induction is with
  | nil => rfl
  | cons i is ih => exact ih

theorem doubles_batch (e : Weight n) : doubles (batch e) = 1 := by
  rw [batch,doubles_append,doubles_append,doubles_digits]
  rfl

theorem doubles_plan (h : ℕ) (w : Weight n) : doubles (plan h w) = h := by
  induction h generalizing w with
  | zero => rfl
  | succ h ih => rw [plan,doubles_append,doubles_batch,ih,Nat.one_add]

theorem batch_passage (h : ℕ) (v : Weight n) (hd : 0 ≤ d)
    (hb : Bounded f d) (hs : Valid f u s) (hp : s.prec = budget n d) :
    Passage f d u s (batch (bits h v)) (advance h u v)
      (roundStep d (bits h v) s) := by
  have he := round_passage (bits h v) hd hb hs hp
  simp only [digitOps,bits,bit_exact] at he
  exact he

theorem plan_passage (hw : narrow h v) (hd : 0 ≤ d)
    (hb : Bounded f d) (hs : Valid f u s) (hp : s.prec = budget n d) :
    ∃ t, Passage f d u s (plan h v) (combine h u v) t ∧
      Valid f (combine h u v) t ∧ t.prec = budget n d := by
  induction h generalizing s u v with
  | zero =>
    rw [combine_zero u hw]
    exact ⟨s,.nil _ _ hs,hs,hp⟩
  | succ h ih =>
    have hx := batch_passage h v hd hb hs hp
    obtain ⟨hr,he,_⟩ := round_valid (bits h v) hd hb (fun i => bit_bound _ _) hs hp
    obtain ⟨t,ht,ht',hp'⟩ := ih (next_small hw) (u := advance h u v) hr he
    rw [combine_step] at ht ht'
    exact ⟨t,hx.append ht,ht',hp'⟩

theorem start_passage (hw : narrow h v) (hd : 0 ≤ d)
    (hb : Bounded f d) (hn : f ≠ []) :
    ∃ t, Passage f d (fun _ => 0) (initial (budget n d) f) (plan h v) v t ∧
      Valid f v t ∧ t.prec = budget n d := by
  simpa only [combine_start] using
    plan_passage hw hd hb (initial_valid (budget_pos n hd) hn) rfl

end RCost

end

section
/-
Proof-level command suffixes for two nested bounded loops. Their
one-step expansions expose exactly one runtime command each.
-/

namespace RCost
open WScaling

variable {n h i j : ℕ}

def peel (h : ℕ) (x : ℤ) : ℕ → ℤ
  | 0 => x
  | i+1 => tail (place (h-(i+1))) (peel h x i)

def rest (h : ℕ) (w : Weight n) (i : ℕ) : Weight n := fun a => peel h (w a) i

def signs (h : ℕ) (w : Weight n) (i : ℕ) := bits (h-(i+1)) (rest h w i)

def outer (h : ℕ) (w : Weight n) (i : ℕ) := plan (h-i) (rest h w i)

def inner (h : ℕ) (w : Weight n) (i j : ℕ) : List (Op n) :=
  ((List.finRange n).drop j).map (fun a => .digit a (signs h w i a)) ++
    .cut :: outer h w (i+1)

theorem rest_small {w : Weight n} (hw : narrow h w) (hi : i ≤ h) :
    narrow (h-i) (rest h w i) := by
  induction i with
  | zero => exact hw
  | succ i hv =>
    have hs := hv (by omega)
    rw [show h-i = h-(i+1)+1 by omega] at hs
    exact next_small hs

theorem outer_step (w : Weight n) (hi : i < h) :
    outer h w i = .twice :: inner h w i 0 := by
  unfold outer
  rw [show h-i = h-(i+1)+1 by omega,plan]
  simp only [batch,List.append_assoc,List.cons_append,List.nil_append,inner,
    List.drop_zero,outer,signs]
  rfl

theorem outer_end (h : ℕ) (w : Weight n) : outer h w h = [] := by
  rw [outer,Nat.sub_self,plan]

theorem inner_step (h : ℕ) (w : Weight n) (i : ℕ) (hj : j < n) :
    inner h w i j = .digit ⟨j,hj⟩ (signs h w i ⟨j,hj⟩) :: inner h w i (j+1) := by
  have hd : j < (List.finRange n).length := by simpa
  have he := List.drop_eq_getElem_cons hd
  simp only [inner]
  rw [he,List.map_cons,List.cons_append]
  simp

theorem inner_end (h : ℕ) (w : Weight n) (i : ℕ) :
    inner h w i n = .cut :: outer h w (i+1) := by simp [inner]

theorem doubles_outer (h : ℕ) (w : Weight n) (i : ℕ) :
    doubles (outer h w i) = h-i := doubles_plan _ _

theorem doubles_inner (h : ℕ) (w : Weight n) (i j : ℕ) :
    doubles (inner h w i j) = h-(i+1) := by
  rw [inner,doubles_append,doubles_digits,doubles,doubles_outer,Nat.zero_add]

end RCost

end

section
/-
Loop assertions on the mathematical state. The nonnegative width
and offset bounds apply at every step, not just at round boundaries.
No complete polynomial or complete state is a runtime input.
-/

namespace RCost
open WScaling

variable {n h d : ℕ} {k : Type} {f : Support n k} {p v : Weight n}
    {s t : State n k} {op : Op n} {ops : List (Op n)}

def quota (n h : ℕ) := h * (n+2)

structure Path (f : Support n k) (d h : ℕ) (v : Weight n) (ops : List (Op n))
    (p : Weight n) (s : State n k) : Prop where
  valid : Valid f p s
  remaining : ∃ t, Passage f d p s ops v t
  length : ops.length ≤ quota n h
  precision : 0 < s.prec ∧ s.prec ≤ 2 * budget n d
  offset : s.mu.natAbs ≤ (d+1)*2^(quota n h-ops.length)

theorem Path.start (hw : narrow h v) (hb : Bounded f d) (hn : f ≠ []) :
    Path f d h v (outer h v 0) (fun _ => 0) (initial (budget n d) f) := by
  obtain ⟨t,hp,_⟩ := start_passage hw (Int.natCast_nonneg _) hb hn
  have he := budget_pos n (Int.natCast_nonneg d)
  exact ⟨initial_valid he hn, ⟨t,hp⟩, (plan_length _ _).le,
    by simp only [initial]; omega,Nat.zero_le _⟩

theorem Path.end_min (hx : Path f d h v [] p s) : IsMin f v s.mu := by
  obtain ⟨_,he⟩ := hx.remaining
  cases he
  exact hx.valid.1

theorem Path.legal (hx : Path f d h v (op::ops) p s) : Legal d s op := by
  obtain ⟨_,he⟩ := hx.remaining
  cases he with
  | cons _ _ _ _ hl _ => exact hl

theorem Path.offset_all (hx : Path f d h v ops p s) :
    s.mu.natAbs ≤ (d+1)*2^(quota n h) :=
  hx.offset.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)))

theorem Path.advance (hx : Path f d h v (op::ops) p s) (hb : Bounded f d) :
    Path f d h v ops (afterOp p op) (applyOp d s op) := by
  have hl := hx.legal
  have hh := hx.length
  rw [List.length_cons] at hh
  have hshift := hx.offset
  rw [List.length_cons] at hshift
  have hx1 : d ≤ (d+1) * 2^(quota n h-(ops.length+1)) :=
    Nat.le_trans (Nat.le_succ d) (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
  have hu : (d+1)*2^(quota n h-ops.length) =
      (d+1)*2^(quota n h-(ops.length+1))*2 := by
    rw [show quota n h-ops.length = quota n h-(ops.length+1)+1 by omega,pow_succ,Nat.mul_assoc]
  refine ⟨?_,?_,by omega,?_,?_⟩
  · obtain ⟨t,he⟩ := hx.remaining
    cases he with
    | cons _ _ _ _ _ ht =>
      cases ht with
      | nil _ _ hv => exact hv
      | cons _ _ _ hv _ _ => exact hv
  · obtain ⟨t,he⟩ := hx.remaining
    cases he with
    | cons _ _ _ _ _ ht => exact ⟨t,ht⟩
  · cases op with
    | twice =>
      change s.prec = budget n d at hl
      change 0 < 2*s.prec ∧ 2*s.prec ≤ _
      have hpos := budget_pos n (Int.natCast_nonneg d)
      omega
    | digit i e =>
      obtain ⟨he,he',hp,_,hs⟩ := hl
      obtain ⟨h1,h2⟩ := step_precision i hx.valid hb ⟨he,he'⟩ hp
      simp only [applyOp]
      omega
    | cut =>
      change 0 < budget n d ∧ budget n d ≤ _
      have hpos := budget_pos n (Int.natCast_nonneg d)
      omega
  · rw [hu]
    cases op with
    | twice =>
      change (2*s.mu).natAbs ≤ _
      omega
    | digit i e =>
      obtain ⟨he,he',hp,_⟩ := hl
      have hloss := loss_bounds i hx.valid hb (e := e) ⟨he,he'⟩ hp
      change (s.mu - WScaling.offset d e + loss d i e s).natAbs ≤ _
      unfold WScaling.offset
      split <;> omega
    | cut =>
      change s.mu.natAbs ≤ _
      omega

end RCost

end

section
/-
Maximum absolute input weight by comparison. Upper bounds on the
bit widths of the pointwise residual scan and the offset register.
-/

namespace RCost
open Cost (nb ib)
open Cost (nb_of_le nb_mono nb_mul)
open WScaling

variable {n h : ℕ} {w : Weight n}

def prefixMax (w : Weight n) (j : ℕ) : ℤ :=
  maxAt w ((List.finRange n).take j)

theorem maxAt_last (w : Weight n) (a : List (Fin n)) (i : Fin n) :
    maxAt w (a ++ [i]) = max (maxAt w a) (w i).natAbs := by
  induction a with
  | nil => simp [maxAt]
  | cons j a ih => simp only [List.cons_append,maxAt,ih,max_assoc]

theorem prefixMax_step (w : Weight n) (j : ℕ) (hj : j < n) :
    prefixMax w (j+1) = max (prefixMax w j) |w ⟨j,hj⟩| := by
  unfold prefixMax
  have he : j < (List.finRange n).length := by simpa
  rw [List.take_succ_eq_append_getElem he,maxAt_last,Nat.cast_max,Int.natCast_natAbs]
  simp

theorem prefixMax_end (w : Weight n) : prefixMax w n = norm w := by
  have he : (List.finRange n).length ≤ n := by simp
  rw [prefixMax,List.take_of_length_le he,norm]

theorem magnitude {z : ℤ} (h : z.natAbs ≤ 2^n) : ib z ≤ n+2 :=
  Nat.succ_le_succ (nb_of_le h)

theorem prefixMax_width (hw : narrow h w) (j : ℕ) : ib (prefixMax w j) ≤ h+2 := by
  apply magnitude
  unfold prefixMax
  rw [Int.natAbs_natCast]
  generalize (List.finRange n).take j = a
  induction a with
  | nil => exact Nat.zero_le _
  | cons i a ih => exact max_le (hw i).le ih

theorem place_width (i : ℕ) : ib (place i) ≤ i+2 := by
  apply magnitude
  rw [place_eq,Int.natAbs_natCast]

theorem peel_width {x : ℤ} (hx : x.natAbs < 2^h) {i : ℕ} (hi : i ≤ h) :
    ib (peel h x i) ≤ h+2 := by
  have he : narrow h (fun _ : Fin 1 => x) := fun _ => hx
  apply magnitude
  exact (rest_small he hi 0).le.trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))

theorem register_width {d : ℕ} {k : Type} {f : Support n k} {ops : List (WScaling.Op n)}
    {p : Weight n} {s : State n k} (g : Path f d h w ops p s) :
    ib s.mu ≤ nb (d+1) + quota n h + 2 := by
  unfold ib
  have ht := (nb_mono g.offset_all).trans (nb_mul _ _)
  have he := nb_of_le (show 2^quota n h ≤ 2^quota n h from le_rfl)
  omega

end RCost

end

noncomputable section
namespace RCost
open Cost (Val)
open WScaling

variable {n m N : ℕ} {w : Weight n}

theorem target_left {i : Fin (n+m)} (hi : i.val < n) :
    target w m N i = -w ⟨i.val,hi⟩ := by
  have he : i = Fin.castAdd m ⟨i.val,hi⟩ := Fin.ext rfl
  conv_lhs => rw [he,target_cases,Fin.addCases_left]

theorem target_right {i : Fin (n+m)} (hi : ¬i.val < n) :
    target w m N i = 2*barrier w N + 1 := by
  have he : i = Fin.natAdd n (⟨i.val-n,by omega⟩ : Fin m) := by
    apply Fin.ext
    simp
    omega
  rw [he,target_cases,Fin.addCases_right]

def output (K : Type) : Option ℤ → Val K
  | none => .pair (.nat 0) (.int 0)
  | some z => .pair (.nat 1) (.int z)

end RCost

end

/-
Runtime state for signed scaling. Arithmetic steps store only the
offset, precision, numerical center and bounded-support coefficient
table. The mathematical list in WScaling.State stays in the proof.
-/

noncomputable section
namespace RCost
open WScaling WScaling.Polynomial WScaling.Interface WSlope.Global

variable {n a d P : ℕ} {k : Type} [Field k]

structure Snapshot (n a d : ℕ) (k : Type) where
  mu : ℤ
  prec : ℕ
  center : Fin n → k
  table : Sparse prec a d (Fin n) k

def view (a d : ℕ) (F : Poly n k) (p : Weight n) (s : State n k) (θ : Fin n → k) :
    Snapshot n a d k :=
  ⟨s.mu,s.prec.toNat,θ,snapshot a d θ (current F p s.mu s.prec.toNat)⟩

def twiceTable (T : Sparse P a d (Fin n) k) : Sparse (2*P) a d (Fin n) k :=
  fun i α => if i.val % 2 = 0 then T ⟨i.val / 2,by omega⟩ α else 0

def twice (b : Snapshot n a d k) : Snapshot n a d k :=
  ⟨2*b.mu,2*b.prec,b.center,twiceTable b.table⟩

theorem twiceTable_snapshot (a d : ℕ) (F : Poly n k) (p : Weight n) (μ : ℤ)
    (θ : Fin n → k) (P : ℕ) :
    twiceTable (snapshot a d θ (current F p μ P)) =
      snapshot a d θ (current F (fun i => 2*p i) (2*μ) (2*P)) := by
  funext j α
  obtain ⟨he,ho⟩ := normalized_double p μ F (j.val/2 : ℕ)
  simp only [twiceTable,snapshot,observe,coefficients,current,window]
  split
  next hj =>
    rw [show (j.val : ℤ) = 2*((j.val/2 : ℕ) : ℤ) by omega,he]
  next hj =>
    rw [show (j.val : ℤ) = 2*((j.val/2 : ℕ) : ℤ)+1 by omega,ho,map_zero,
      MvPolynomial.coeff_zero]

theorem twice_view (a d : ℕ) (F : Poly n k) (p : Weight n) (s : State n k)
    (θ : Fin n → k) :
    twice (view a d F p s θ) =
      view a d F (afterOp p .twice) (applyOp d s .twice) θ := by
  simp only [twice,view,afterOp,applyOp,double,twiceTable_snapshot]
  rw [show (2*s.prec).toNat = 2*s.prec.toNat by omega]

end RCost

end

/-
Coefficient expansion used only to measure heights. Slicing by weight
and coefficient extraction after translation are linear maps. The
weight and the t-exponent intervene solely in a yes/no condition.
-/

noncomputable section
namespace RCost.Expansion
open MvPolynomial WScaling WScaling.Polynomial WeightedCube
open scoped Classical

variable {n m : ℕ} {k : Type} [Field k] (p : Weight n) (μ j : ℤ)
    (θ : Fin n → k) (β : Mon n)

def lane (F : Poly n k) : k :=
  coeff β (shift θ (normalized p μ F j))

theorem lane_sum {ι : Type} (s : Finset ι) (f : ι → Poly n k) :
    lane p μ j θ β (∑ i ∈ s, f i) = ∑ i ∈ s, lane p μ j θ β (f i) := by
  have he : normalized p μ (∑ i ∈ s, f i) j = ∑ i ∈ s, normalized p μ (f i) j := by
    apply MvPolynomial.ext
    intro b
    simp only [normalized_coeff,coeff_sum]
    split <;> simp_all
  rw [lane,he,map_sum,coeff_sum]
  rfl

theorem lane_scalar (a : k) (F : Poly n k) :
    lane p μ j θ β (C a * F) = a * lane p μ j θ β F := by
  have he : normalized p μ (C a * F) j = C a * normalized p μ F j := by
    apply MvPolynomial.ext
    intro b
    rw [normalized_coeff,coeff_C_mul,coeff_C_mul,normalized_coeff]
    split <;> simp
  rw [lane,he,map_mul,shift_C,coeff_C_mul,lane]

theorem lane_monomial (a : Mon n) :
    lane p μ j θ β (monomial a 1) =
      if dot p a - μ = j then coeff β (shift θ (monomial a 1)) else 0 := by
  have he : normalized p μ (monomial a 1 : Poly n k) j =
      if dot p a - μ = j then monomial a 1 else 0 := by
    apply MvPolynomial.ext
    intro b
    rw [normalized_coeff]
    by_cases h : a = b
    · subst b
      split <;> simp
    · split_ifs <;> simp [coeff_monomial,h]
  rw [lane,he]
  split <;> simp

abbrev Choice (n m : ℕ) := Fin m → Option (Fin n)

def label : Option (Fin n) → Mon n
  | none => 0
  | some i => Finsupp.single i 1

def power (q : Choice n m) := ∑ i, label (q i)

def atom (k : Type) [Field k] (q : Option (Fin n)) : Poly n k := monomial (label q) 1

theorem atom_none : atom k (none : Option (Fin n)) = 1 := rfl
theorem atom_some (i : Fin n) : atom k (some i) = X i := rfl

theorem atom_product (k : Type) [Field k] (q : Choice n m) :
    ∏ i, atom k (q i) = monomial (power q) 1 := by
  unfold power
  generalize (Finset.univ : Finset (Fin m)) = s
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty,Finset.sum_empty]; rfl
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi,ih,atom,monomial_mul,one_mul]

end RCost.Expansion

end

/-
The shift of a product chosen from matrix entries. Each original
factor either remains a variable or contributes a coordinate of the
center. A missing variable is a constant with two formal choices,
one of which has zero coefficient.
-/

noncomputable section
namespace RCost.Expansion
open MvPolynomial WScaling WScaling.Polynomial WeightedCube

variable {n m : ℕ} {k : Type} [Field k] (θ : Fin n → k)

def mask (q : Choice n m) (b : Fin m → Bool) : Choice n m :=
  fun i => if b i then q i else none

def evalPart (e : Option (Fin n)) (b : Bool) : k :=
  if b then 1 else match e with
    | none => 0
    | some j => θ j

theorem shift_atom (e : Option (Fin n)) :
    shift θ (atom k e) =
      ∑ b : Bool, C (evalPart θ e b) * atom k (if b then e else none) := by
  rw [Fintype.sum_bool]
  cases e with
  | none => simp [atom_none,evalPart]
  | some i =>
    rw [atom_some]
    have he : shift θ (X i) = X i + C (θ i) := eval₂Hom_X' _ _ _
    rw [he]
    simp [evalPart,atom_none,atom_some]

theorem atom_factor (a : Fin m → k) (q : Choice n m) :
    (∏ i, C (a i) * atom k (q i)) = C (∏ i, a i) * monomial (power q) 1 := by
  rw [Finset.prod_mul_distrib,atom_product,map_prod]

theorem shift_choice (q : Choice n m) :
    shift θ (monomial (power q) 1) =
      ∑ b : Fin m → Bool, C (∏ i, evalPart θ (q i) (b i)) *
        monomial (power (mask q b)) 1 := by
  rw [← atom_product k q,map_prod]
  simp_rw [shift_atom]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro b _
  exact atom_factor (fun i => evalPart θ (q i) (b i)) (mask q b)

theorem shift_choice_coeff (q : Choice n m) (β : Mon n) :
    coeff β (shift θ (monomial (power q) 1)) =
      ∑ b : Fin m → Bool,
        if power (mask q b) = β then ∏ i, evalPart θ (q i) (b i) else 0 := by
  rw [shift_choice,coeff_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [coeff_C_mul,coeff_monomial]
  split <;> simp

end RCost.Expansion

end
