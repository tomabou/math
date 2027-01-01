import WLMI.Circuits.SeriesProgram

/-! # Executing a fixed local scalar program with a shorter alphabet -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open Weave Filter Function Finset
open scoped Classical

open WLMI.Flag WLMI.Model
variable {K A B : Type} [Field K] [DecidableEq K] [Fintype A] [Fintype B]
  {l m n k t b : ℕ} {C : Scope}

def trim (h : l ≤ n) (a : Alphabet K n) : Alphabet K l := fun i => a (Fin.castLE h i)

theorem letter_trim (h : l ≤ n) (a : Alphabet K n) (v : Word l) :
    letter (trim h a) v = letter a (bits v) := by
  simp only [letter,sumRange_eq]
  apply sum_of_injOn (Fin.castLE h)
  · exact (Fin.castLE_injective h).injOn
  · exact fun _ _ => mem_univ _
  · intro i _ hi
    have e : ¬ i.val < l := fun e => hi ⟨⟨i.val,e⟩,mem_univ _,rfl⟩
    simp [bits,e]
  · intro i _
    simp [bits,i.isLt,trim]

theorem trim_distinct (h : l ≤ n) {a : Alphabet K n} (ha : Distinct a) :
    Distinct (trim h a) := by
  intro x y he
  apply bits_inj h
  exact ha (by simpa only [letter_trim] using he)

def Stage.take (p : Stage) (h : l ≤ p.t) : Sample ℚ l :=
  ⟨p.letters.w,trim h p.letters.val,trim_distinct h p.letters.property⟩

def evalLocal (l : ℕ) (p : Stage) (x : Weave.R ℚ l) : p.K :=
  if e : l ≤ p.t then x (p.take e) else 0

/-- Expand a fixed coefficient expression using only field operations.
Its finite size contributes to the constant depending on the fixed scheme. -/
theorem expand_local {x : Weave.R ℚ l} (hx : ScalarExpr x) :
    KG C (fun p _ => evalLocal l p x) := by
  have hh := eventually_height (eventually_ge_atTop l)
  induction hx with
  | zero =>
    refine KG.zero.congr ?_
    filter_upwards [hh] with p h
    intro; simp [evalLocal,h]; rfl
  | one =>
    refine KG.one.congr ?_
    filter_upwards [hh] with p h
    intro; simp [evalLocal,h]; rfl
  | read i =>
    refine (Gen.cell Gen.alphabet (NatG.const i.val)).congr ?_
    filter_upwards [hh,space Expo.nat] with p h e
    intro
    have ht := i.isLt.trans_le h
    simp [evalLocal,h,Stage.seed,addr,ht,ht.trans e,Stage.take,trim]
    rfl
  | mul _ _ a b =>
    refine (KG.mul a b).congr ?_
    filter_upwards [hh] with p h
    intro; simp [evalLocal,h]; rfl
  | add _ _ a b =>
    refine (KG.add a b).congr ?_
    filter_upwards [hh] with p h
    intro; simp [evalLocal,h]; rfl
  | sub _ _ a b =>
    refine (KG.sub a b).congr ?_
    filter_upwards [hh] with p h
    intro; simp [evalLocal,h]; rfl
  | inv _ a =>
    refine (KG.inv a).congr ?_
    filter_upwards [hh] with p h
    intro; simp [evalLocal,h]; rfl

theorem constant {x : Weave.R ℚ l} (hx : Ready x t) :
    KG C (fun p _ => evalLocal l p x) := by
  obtain ⟨_,e,_⟩ := hx
  exact expand_local e

theorem any_entry {M : Matrix A B (Weave.R ℚ l)} (h : Wire M t)
    (i : A) (j : B) : ∃ s, Ready (M i j) s := by
  induction h with
  | flat c h =>
    rcases h i j with hx|⟨_,hx⟩
    · rw [hx]; exact ⟨_,Ready.zero⟩
    · exact ⟨_,hx⟩
  | @step _ T _ _ _ _ X Y _ _ _ _ left right =>
    choose s hs using fun k => left i k
    choose r hr using fun k => right k j
    rw [Matrix.mul_apply]
    exact ⟨_,Ready.sum (t:=univ.sup fun k => s k+r k+3)
      (fun k => ((hs k).mul (hr k)).mono (le_sup (f:=fun k => s k+r k+3) (mem_univ k))) _⟩
  | mono _ _ h => exact h i j

end WLMI.Design
end

/-! # Uniform powers of a dense local substitution -/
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

abbrev tensor {X Y K : Type} [Field K] (A : Matrix X Y K) (d : ℕ) :
    Matrix (Fin d → X) (Fin d → Y) K :=
  Matrix.of fun x y => ∏ i, A (x i) (y i)

abbrev thick {K : Type} [Field K] (M : Tri K) (d : ℕ) : Tri K :=
  tri fun (x : Fin d → M.X) (y : Fin d → M.Y) (z : Fin d → M.Z) =>
    ∏ i, M.val (x i) (y i) (z i)

theorem tensor_maps {K : Type} [Field K] {M N : Tri K}
    {A : Matrix M.X N.X K} {B : Matrix M.Y N.Y K} {Z : Matrix M.Z N.Z K}
    (h : M.Maps N A B Z) (d : ℕ) :
    (thick M d).Maps (thick N d) (tensor A d) (tensor B d) (tensor Z d) := by
  intro i j k
  change (∏ r, N.val (i r) (j r) (k r)) =
    ∑ u : Fin d → M.X, ∑ v : Fin d → M.Y, ∑ w : Fin d → M.Z,
      (∏ r, M.val (u r) (v r) (w r)) * (∏ r, A (u r) (i r)) *
        (∏ r, B (v r) (j r)) * ∏ r, Z (w r) (k r)
  unfold Tri.Maps at h
  simp only [h,Tri.eval,←prod_mul_distrib]
  rw [Fintype.prod_sum]
  apply sum_congr rfl; intro u _
  rw [Fintype.prod_sum]
  apply sum_congr rfl; intro v _
  rw [Fintype.prod_sum]

structure Short (P : Frame) (d : ℕ → ℕ) : Prop where
  x : Expo (fun t => P.X.n t ^ d t)
  y : Expo (fun t => P.Y.n t ^ d t)
  z : Expo (fun t => P.Z.n t ^ d t)

abbrev Frame.words (P : Frame) (d : ℕ → ℕ) (hp : Short P d) : Frame :=
  ⟨P.X.word d hp.x,P.Y.word d hp.y,P.Z.word d hp.z,
    fun p i j k => ∏ r : Fin (d p.t), P.val p (i r) (j r) (k r)⟩

theorem repeat_step (hp : Short P d) (hq : Short Q d) (hd : Poly d) (hx : Poly P.X.n)
    {A : Mat P.X Q.X} {B : Mat P.Y Q.Y} {Z : Mat P.Z Q.Z}
    (da : Entries A) (db : Entries B) (dz : Entries Z)
    (hl : ∀ᶠ p in stages, Q.X.n p.t ≤ P.X.n p.t)
    (h : ∀ᶠ p in stages, (P.form p).Maps (Q.form p) (A p) (B p) (Z p)) :
    (P.words d hp).Step (Q.words d hq) := by
  refine ⟨hl.mono fun p g => Nat.pow_le_pow_left g (d p.t),
    _,_,_,Efficient.word da hd hx hl,db.word hd.expo,dz.word hd.expo,?_⟩
  exact h.mono fun p h => tensor_maps h (d p.t)

abbrev Frame.fixed {K : Type*} [CommRing K] (P : Tri K) (F : ∀ p : Stage, K → p.K) : Frame :=
  ⟨.std P.X,.std P.Y,.std P.Z,fun p x y z => F p (P.val x y z)⟩

theorem fixed_short {K : Type*} [CommRing K] (P : Tri K) (F : ∀ p : Stage, K → p.K) :
    Short (Frame.fixed P F) id :=
  ⟨Expo.grow (count P.X),Expo.grow (count P.Y),Expo.grow (count P.Z)⟩

abbrev Frame.long {K : Type*} [CommRing K] (P : Tri K) (F : ∀ p : Stage, K → p.K) :=
  (Frame.fixed P F).words id (fixed_short P F)

end WLMI.Design
end

/-! # Turning a fixed symbolic restriction into a generated tensor power -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open Weave Filter Function Finset
open scoped Classical

open WLMI.Flag WLMI.Model
variable {K A B : Type} [Field K] [DecidableEq K] [Fintype A] [Fintype B]
  {l m n k t b : ℕ} {C : Scope}

open Matrix

def symbol [Nonempty A] [Nonempty B] (M : Matrix A B (Weave.R ℚ l)) :
    Mat (.std A) (.std B) :=
  fun p => Matrix.of fun i j => evalLocal l p (M i j)

theorem symbol_entries [Nonempty A] [Nonempty B]
    {M : Matrix A B (Weave.R ℚ l)} (h : Wire M t) : Entries (symbol M) := by
  intro C x y hx hy
  refine hx.select (X:=.field) (fun i p u => evalLocal l p (M i (y p u))) ?_
  intro i
  refine hy.select (X:=.field) (fun j p _ => evalLocal l p (M i j)) ?_
  intro j
  obtain ⟨_,g⟩ := any_entry h i j
  exact constant g

variable {P Q : Tri (Weave.R ℚ l)}

theorem local_eq {p : Stage} (h : l ≤ p.t) (x : Weave.R ℚ l) :
    evalLocal l p x = x (p.take h) := by simp [evalLocal,h]; rfl

theorem symbolic_step (h : P.Change Q t b) :
    (Frame.long P (evalLocal l)).Step (Frame.long Q (evalLocal l)) := by
  obtain ⟨hn,X,Y,Z,f,hx,hy,hz⟩ := h
  refine repeat_step _ _ Poly.nat (Poly.const P.size)
    (symbol_entries hx) (symbol_entries hy) (symbol_entries hz)
    (Eventually.of_forall fun _ => hn) ?_
  filter_upwards [eventually_height (eventually_ge_atTop l)] with p h
  intro i j k
  have e := congrFun (f i j k) (p.take h)
  simp only [Tri.eval,Finset.sum_apply,Pi.mul_apply] at e
  simp only [Frame.form,Frame.fixed,tri,Tri.eval,symbol,local_eq h]
  exact e

theorem long_iso {F : Type*} [CommRing F] (E : ∀ p : Stage, F → p.K)
    {M N : Tri F} (h : M.Iso N) :
    (Frame.long M E).Iso (Frame.long N E) := by
  obtain ⟨a,b,c,h⟩ := h
  refine ⟨.pointwise a,.pointwise b,.pointwise c,Eventually.of_forall fun p x y z => ?_⟩
  exact prod_congr (rfl : (univ : Finset (Fin p.t)) = univ)
    fun i _ => congrArg (E p) (h (x i) (y i) (z i))

def many (U : Shape (Weave.R ℚ l)) : Family :=
  Quotient.liftOn U (fun p => family (Frame.long p (evalLocal l)))
    fun _ _ h => same (long_iso _ h)

theorem many_rel {U V : Shape (Weave.R ℚ l)} (h : Rel U V t b) :
    Moves (many U) (many V) := by
  revert h
  exact Quotient.inductionOn₂ U V fun _ _ h => symbolic_step h

theorem many_lift (U : Shape ℤ) (l : ℕ) :
    many (lift U (Weave.R ℚ l)) = powers U := by
  refine Quotient.inductionOn U fun m => ?_
  apply same
  refine ⟨.refl _,.refl _,.refl _,?_⟩
  filter_upwards [eventually_height (eventually_ge_atTop l)] with p h
  intro x y z
  change (∏ i : Fin p.t, evalLocal l p ((m.val (x i) (y i) (z i) : ℤ) : Weave.R ℚ l)) =
    ∏ i : Fin p.t, (m.val (x i) (y i) (z i) : p.K)
  simp [evalLocal,h]; rfl

end WLMI.Design
end
