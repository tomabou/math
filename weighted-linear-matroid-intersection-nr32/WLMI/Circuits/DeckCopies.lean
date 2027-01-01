import WLMI.Circuits.FlipFamilies
import WLMI.Circuits.SlotSeal

/-! # Simultaneous tensor powers and efficient reshaping -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open Weave Filter Function Finset
open scoped Classical
variable {C D : Scope} {m n d a b : ℕ → ℕ}
variable {U V W T : Band}

variable {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]

theorem Rep.pointwise {x : C.Item (Band.power A)} (hx : Rep C (Band.power A) x)
    (f : A → B) :
    Rep C (Band.power B) (fun p w i => f (x p w i)) := by
  let r : C.Aux := fun p _ => p.t
  let j : ∀ p, (C.each r).D p → Fin p.t := fun _ v => v.2
  have he := Rep.digit (C:=C.each r) (U:=Band.std A) (d:=id) (h:=Expo.grow (count A))
    (i:=j) (hx.each r) Expo.nat (NatG.index r)
  exact Rep.word Expo.nat (he.map f)

def Shuffle.pointwise (f : A ≃ B) : Shuffle (Band.power A) (Band.power B) :=
  ofEquiv (fun _ => Equiv.arrowCongr (Equiv.refl _) f) fun h => h.pointwise f

def Shuffle.unzip (A B : Type) [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] :
    Shuffle (Band.power (A × B)) ((Band.power A) ⊠ᵦ (Band.power B)) :=
  ofEquiv (fun _ => Equiv.arrowProdEquivProdArrow _ _ _) fun h =>
    (h.pointwise Prod.fst).pair (h.pointwise Prod.snd)

def Shuffle.terminal : Shuffle (Band.power Unit) Band.single :=
  .index (Eventually.of_forall fun t => by
    change count Unit ^ t = count Unit
    simp [count])

abbrev Frame.powers (P : Tri ℤ) : Frame :=
  ⟨Band.power P.X,Band.power P.Y,Band.power P.Z,
    fun p x y z => ∏ i : Fin p.t, (P.val (x i) (y i) (z i) : p.K)⟩

theorem powers_iso {P Q : Tri ℤ} (h : P.Iso Q) :
    (Frame.powers P).Iso (Frame.powers Q) := by
  obtain ⟨a,b,c,h⟩ := h
  refine ⟨.pointwise a,.pointwise b,.pointwise c,Eventually.of_forall fun p x y z => ?_⟩
  exact prod_congr (rfl : (univ : Finset (Fin p.t)) = univ) fun i _ => congrArg (fun q : ℤ => (q:p.K)) (h (x i) (y i) (z i))

def powers (P : Shape ℤ) : Family := Quotient.liftOn P (fun p => family (Frame.powers p))
  fun _ _ h => same (powers_iso h)

@[simp] theorem powers_one : powers 1 = 1 := by
  apply same
  refine ⟨.terminal,.terminal,.terminal,Eventually.of_forall fun p i j k => ?_⟩
  change (∏ _ : Fin p.t, ((1:ℤ) : p.K)) = 1
  simp

theorem powers_mul (P Q : Shape ℤ) : powers (P*Q) = powers P * powers Q := by
  refine Quotient.inductionOn₂ P Q fun p q => ?_
  apply same
  refine ⟨.unzip _ _,.unzip _ _,.unzip _ _,Eventually.of_forall fun s x y z => ?_⟩
  change (∏ i : Fin s.t, ((p.val (x i).1 (y i).1 (z i).1 *
    q.val (x i).2 (y i).2 (z i).2 : ℤ) : s.K)) = _
  simp only [Int.cast_mul,prod_mul_distrib]
  rfl

theorem powers_flip (P : Shape ℤ) : powers P.flip = (powers P).flip :=
  Quotient.inductionOn P fun _ => rfl

end WLMI.Design
end

/-! # Fixed elementary tensors in the family quotient -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open Weave Filter Function Finset
open scoped Classical
variable {C D : Scope} {m n d a b : ℕ → ℕ}
variable {U V W T : Band}

theorem word_delta {K A : Type} [Field K] {n : ℕ} (x y : Fin n → A) :
    (∏ i, ((delta (x i) (y i) : ℤ) : K)) = delta x y := by
  by_cases h : x = y
  · subst y; simp
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := not_forall.mp (mt funext h)
  rw [delta_ne h]; exact prod_eq_zero (mem_univ i) (by rw [delta_ne hi,Int.cast_zero])

variable {k : ℕ}

theorem band_count (hk : 1 ≤ k) :
    ∀ᶠ t : ℕ in atTop, (Band.power (Index k)).n t = k^t := by
  exact Eventually.of_forall fun t => congrArg (fun m => m^t) (card_idx hk)

theorem powers_A (hk : 1 ≤ k) : powers (Weave.A k) = aa (fun t => k^t) := by
  rw [← aa_eq _ (band_count hk)]
  apply same
  refine ⟨.refl _,.refl _,.terminal,Eventually.of_forall fun p x y z => ?_⟩
  exact word_delta x y

theorem powers_B (hk : 1 ≤ k) : powers (Weave.B k) = bb (fun t => k^t) := by
  rw [← bb_eq _ (band_count hk)]
  apply same
  refine ⟨.refl _,.terminal,.refl _,Eventually.of_forall fun p x y z => ?_⟩
  exact word_delta x z

theorem powers_C (hk : 1 ≤ k) : powers (Weave.C k) = cc (fun t => k^t) := by
  rw [← cc_eq _ (band_count hk)]
  apply same
  refine ⟨.terminal,.refl _,.refl _,Eventually.of_forall fun p x y z => ?_⟩
  exact word_delta y z

theorem powers_D (hk : 1 ≤ k) : powers (Weave.D k) = dd (fun t => k^t) := by
  rw [← dd_eq _ (band_count hk)]
  apply same
  refine ⟨.refl _,.refl _,.refl _,Eventually.of_forall fun p x y z => ?_⟩
  change (∏ i : Fin p.t, ((delta (x i) (y i) * delta (x i) (z i) : ℤ) : p.K)) =
    delta x y * delta x z
  simp only [Int.cast_mul,prod_mul_distrib,word_delta]

theorem powers_H (hk : 1 ≤ k) : powers (Weave.H k) = hh (fun t => k^t) := by
  simp only [Weave.H,hh,powers_mul,powers_A hk,powers_B hk,powers_C hk,powers_D hk]

end WLMI.Design
end

/-! # Generation of individual matrix entries in the small setup phase -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open Weave Filter Function Finset
open scoped Classical
variable {C D : Scope} {m n d a b : ℕ → ℕ}
variable {U V W T : Band}
open Matrix
open scoped Kronecker

abbrev Mat (U V : Band) := ∀ p : Stage, Matrix (U.Obj p.t) (V.Obj p.t) p.K

def Entries {U V : Band} (A : Mat U V) :=
  ∀ {C : Scope} {x : C.Item U} {y : C.Item V}, Rep C U x → Rep C V y →
    KG C (fun p w => A p (x p w) (y p w))

theorem KG.delta {x y : C.Item U} (h : Rep C U x) (g : Rep C U y) :
    KG C (fun p w => Weave.delta (x p w) (y p w)) :=
  Gen.classicalIf (h.eq g) KG.one KG.zero

theorem Entries.project {f : Route V U} (h : Regular V U f) :
    Entries (U:=U) (V:=V) (fun p => Weave.project (f p.t)) :=
  fun a b => KG.delta a (h b)

variable {A : Mat U V} {B : Mat V W} {E : Mat W T}

theorem Entries.mul (ha : Entries A) (hb : Entries B) :
    Entries (U:=U) (V:=W) (fun p => A p*B p) := by
  intro C x y hx hy
  simp only [Matrix.mul_apply]
  exact KG.over V (KG.mul (ha (hx.each _) (V.read C)) (hb (V.read C) (hy.each _)))

theorem Entries.kr (h : Entries A) (g : Entries E) :
    Entries (U:=U ⊠ᵦ W) (V:=V ⊠ᵦ T) (fun p => (A p) ⊗ₖ (E p)) :=
  fun a b => KG.mul (h a.fst b.fst) (g a.snd b.snd)

theorem Entries.word {ha : Expo (fun t => U.n t ^ d t)}
    {hb : Expo (fun t => V.n t ^ d t)}
    (h : Entries A) (hd : Expo d) :
    Entries (U:=U.word d ha) (V:=V.word d hb)
      (fun p => Matrix.of fun x y => ∏ i, A p (x i) (y i)) := by
  intro C x y hx hy
  let r : C.Aux := fun p _ => d p.t
  let i : ∀ p, (C.each r).D p → Fin (d p.t) := fun _ v => v.2
  refine KG.prodFin (NatG.slot hd) (Fits.cap hd) ?_
  exact h (Rep.digit (i:=i) (hx.each r) hd (NatG.index r))
    (Rep.digit (i:=i) (hy.each r) hd (NatG.index r))

end WLMI.Design
end

/-!
# A sequence of sparse linear layers

Rows and columns are counted even when empty. A single layer covers
a matrix only if every entry agrees under the stated numberings.
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open Weave Filter Function Finset Matrix
open scoped Classical Kronecker
variable {K X Y Z I : Type} [Field K] [Fintype X] [Fintype Y] [Fintype Z]
  {m n k d a b : ℕ}

def nz (A : Matrix X Y K) : ℕ := ∑ x, ∑ y, if A x y = 0 then 0 else 1

structure Panel (K : Type) where
  rows : ℕ
  cols : ℕ
  data : ℕ → ℕ → K

def Panel.cost (p : Panel K) : ℕ :=
  1+p.rows+p.cols+nz (Matrix.of fun i : Fin p.rows => fun j : Fin p.cols => p.data i j)

structure Deck (K : Type) where
  len : ℕ
  layer : ℕ → Panel K

namespace Deck

def single (p : Panel K) : Deck K := ⟨1,fun _ => p⟩
def join (p q : Deck K) : Deck K :=
  ⟨p.len+q.len,fun i => if i < p.len then p.layer i else q.layer (i-p.len)⟩
def map (f : Panel K → Panel K) (p : Deck K) : Deck K :=
  ⟨p.len, fun i => f (p.layer i)⟩

def cost (p : Deck K) : ℕ := ∑ i ∈ range p.len, (p.layer i).cost

theorem cost_one (p : Panel K) : (single p).cost = p.cost := by simp [cost,single]

theorem cost_join (p q : Deck K) : (p.join q).cost = p.cost+q.cost := by
  simp only [cost,join,sum_range_add]
  apply congrArg₂ (· + ·)
  · exact sum_congr rfl fun i hi => by simp [mem_range.mp hi]
  · exact sum_congr rfl fun i hi => by simp

theorem map_join (f : Panel K → Panel K) (p q : Deck K) :
    (p.join q).map f = (p.map f).join (q.map f) := by
  simp only [join,map,apply_ite f]
  rfl

end Deck

inductive Records {K : Type} [Field K] :
    {X Y : Type} → [Fintype X] → [Fintype Y] → {m n : ℕ} →
    (X ≃ Fin m) → (Y ≃ Fin n) → Matrix X Y K → Deck K → Prop
  | single {X Y : Type} [Fintype X] [Fintype Y] {m n : ℕ}
      {e : X ≃ Fin m} {f : Y ≃ Fin n} {A : Matrix X Y K} {p : Panel K}
      (rows : p.rows = m) (cols : p.cols = n)
      (ok : ∀ x y, p.data (e x).val (f y).val = A x y) :
      Records e f A (.single p)
  | join {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] {m n k : ℕ}
      {e : X ≃ Fin m} {f : Y ≃ Fin n} {g : Z ≃ Fin k}
      {A : Matrix X Y K} {B : Matrix Y Z K} {p q : Deck K}
      (left : Records e f A p) (right : Records f g B q) :
      Records e g (A*B) (p.join q)

variable {e : X ≃ Fin m} {f : Y ≃ Fin n} {A : Matrix X Y K} {p : Panel K} {s : Deck K}

theorem Panel.cost_eq (rows : p.rows = m) (cols : p.cols = n)
    (h : ∀ x y, p.data (e x).val (f y).val = A x y) :
    p.cost = 1+m+n+nz A := by
  subst m n
  simp only [cost,nz,of_apply]
  congr 1
  rw [← Equiv.sum_comp e]
  exact sum_congr rfl fun i _ => by rw [←Equiv.sum_comp f]; simp_rw [h]

end WLMI.Design
end

/-! # Counting stored entries without a free support oracle -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open Weave Filter Function Finset Matrix
open scoped Classical Kronecker
variable {K X Y Z I : Type} [Field K] [Fintype X] [Fintype Y] [Fintype Z]
  {m n k d a b : ℕ}

variable {A : Matrix X Y K}

theorem nz_row (g : X → Y) (h : ∀ x y, y ≠ g x → A x y = 0) : nz A ≤ count X := by
  unfold nz
  apply le_trans (b:=∑ _ : X, 1)
  · refine sum_le_sum fun x _ => ?_
    rw [sum_eq_single (g x)]
    · split <;> omega
    · intro y _ e; simp [h _ _ e]
    · simp
  · simp [count]

theorem nz_transpose (A : Matrix X Y K) : nz Aᵀ = nz A := by
  simp only [nz,transpose_apply]
  exact sum_comm

theorem nz_col (g : Y → X) (h : ∀ x y, x ≠ g y → A x y = 0) : nz A ≤ count Y := by
  rw [←nz_transpose]
  exact nz_row g (fun x y e => h y x e)

theorem nz_all (A : Matrix X Y K) : nz A ≤ count X * count Y := by
  refine le_trans (b:=∑ _ : X, ∑ _ : Y, 1) ?_ (by simp [count])
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => by split <;> omega

variable [Fintype I] [DecidableEq I]
theorem nz_right (A : Matrix X Y K) :
    nz (A ⊗ₖ (1:Matrix I I K)) = nz A * count I := by
  simp only [nz,Fintype.sum_prod_type,kronecker_apply,one_apply,count,sum_mul]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  have e (i : I) : (∑ j : I, if A x y * (if i = j then (1:K) else 0) = 0 then 0 else 1) =
      if A x y = 0 then 0 else 1 := by
    rw [sum_eq_single i]
    · simp
    · intro j _ h; simp [Ne.symm h]
    · simp
  simp_rw [e]
  simp [mul_comm]

theorem nz_left (A : Matrix X Y K) :
    nz ((1:Matrix I I K) ⊗ₖ A) = count I * nz A := by
  simp only [nz,Fintype.sum_prod_type,kronecker_apply,one_apply,count]
  have e (i : I) : (∑ x : X, ∑ j : I, ∑ y : Y,
      if (if i = j then (1:K) else 0) * A x y = 0 then 0 else 1) =
      ∑ x, ∑ y, if A x y = 0 then 0 else 1 := by
    apply sum_congr rfl; intro x _
    rw [sum_eq_single i]
    · simp
    · intro j _ h; simp [Ne.symm h]
    · simp
  simp_rw [e]
  simp

end WLMI.Design
end

/-!
# Interface of the tested small product

Only the first linear map needs sparse layers. Its output dimension H
includes padding for the intermediate layers. The other maps fit in a
single H by H square. The six input coordinates of the bilinear identity
are all tested before a candidate can be selected.
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open Weave Filter Function Finset
open scoped Classical

open Matrix
variable {K : Type} [Field K] {x y z i j k m n d a b t H L N : ℕ}

abbrev Sq (K : Type) (n : ℕ) := Matrix (Fin n) (Fin n) K

def compose (P : ℕ → Sq K H) : ℕ → Sq K H
  | 0 => 1
  | k+1 => compose P k * P k

abbrev settings : Ty := .nat ⊗ₜ .nat ⊗ₜ .nat ⊗ₜ .nat ⊗ₜ .nat
abbrev tableTy : Ty := .tab (.tab .field)
abbrev recipe : Ty := (.nat ⊗ₜ .nat ⊗ₜ .nat) ⊗ₜ .tab tableTy ⊗ₜ tableTy ⊗ₜ tableTy

abbrev Limits := ℕ × ℕ × ℕ × ℕ × ℕ
abbrev Recipe (K : Type) (N : ℕ) := (ℕ × ℕ × ℕ) × (Fin N → Tab K N N) × Tab K N N × Tab K N N

def insidePair (h : m*n ≤ H) (i : Fin m) (j : Fin n) : Fin H :=
  Fin.castLE h (finProdFinEquiv (i,j))

@[simp] theorem insidePair_val (h : m*n ≤ H) (i : Fin m) (j : Fin n) :
    (insidePair h i j).val = j.val + n * i.val := rfl

def FitsBox (x y H : ℕ) (N : ℕ) (l : Limits) :=
  1 ≤ l.2.2.1 ∧ l.2.2.1 ≤ x ∧ l.2.2.1 ≤ y ∧ x ≤ l.1 ∧ y ≤ l.2.1 ∧
    x*y ≤ H ∧ y*l.2.2.1 ≤ H ∧ x*l.2.2.1 ≤ H ∧ H ≤ l.2.2.2.2*(x*y) ∧
    H ≤ N ∧ l.2.2.2.1 ≤ N

def IsProduct (hxy : x*y ≤ H) (hyz : y*z ≤ H) (hxz : x*z ≤ H)
    (A B C : Sq K H) : Prop :=
  ∀ (i : Fin x) (j j' : Fin y) (k : Fin z) (i' : Fin x) (k' : Fin z),
    (∑ r : Fin H, A r (insidePair hxy i j) * B r (insidePair hyz j' k) *
      C r (insidePair hxz i' k')) = delta j j' * delta i i' * delta k k'

def square (H : ℕ) (hn : 0 < N) (A : Tab K N N) : Sq K H :=
  Matrix.of fun i j => A (addr hn i.val) (addr hn j.val)

def plates (H : ℕ) (hn : 0 < N) (A : Fin N → Tab K N N) (i : ℕ) : Sq K H :=
  square H hn (A (addr hn i))

def Affordable (H : ℕ) (hn : 0 < N) (A : Fin N → Tab K N N) (L : ℕ) :=
  ∀ i : Fin L, nz (plates H hn A i.val) ≤ H

def Valid (hn : 0 < N) (l : Limits) (p : Recipe K N) : Prop :=
  ∃ h : FitsBox p.1.1 p.1.2.1 p.1.2.2 N l,
    Affordable p.1.2.2 hn p.2.1 l.2.2.2.1 ∧
    IsProduct h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1
      (compose (plates p.1.2.2 hn p.2.1) l.2.2.2.1)
      (square p.1.2.2 hn p.2.2.1) (square p.1.2.2 hn p.2.2.2)

end WLMI.Design
end

/-! # Generated relabeling when a layer acts on just one factor -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open Weave Filter Function Finset Matrix
open scoped Classical Kronecker
variable {K X Y Z I : Type} [Field K] [Fintype X] [Fintype Y] [Fintype Z]
  {m n k d a b : ℕ}

def Panel.rightCopy (d : ℕ) (p : Panel K) : Panel K :=
  ⟨p.rows*d,p.cols*d,fun i j => if i%d=j%d then p.data (i/d) (j/d) else 0⟩

def Panel.leftCopy (d : ℕ) (p : Panel K) : Panel K :=
  ⟨d*p.rows,d*p.cols,fun i j => if i/p.rows=j/p.cols then p.data (i%p.rows) (j%p.cols) else 0⟩

abbrev number (e : X ≃ Fin m) (f : Y ≃ Fin n) : X × Y ≃ Fin (m*n) :=
  (e.prodCongr f).trans finProdFinEquiv

theorem number_div (e : X ≃ Fin m) (f : Y ≃ Fin n) (x : X × Y) :
    ((number e f) x).val / n = (e x.1).val :=
  congrArg (fun v : Fin m × Fin n => v.1.val)
    (finProdFinEquiv.symm_apply_apply (e x.1,f x.2))

theorem number_mod (e : X ≃ Fin m) (f : Y ≃ Fin n) (x : X × Y) :
    ((number e f) x).val % n = (f x.2).val :=
  congrArg (fun v : Fin m × Fin n => v.2.val)
    (finProdFinEquiv.symm_apply_apply (e x.1,f x.2))

variable [Fintype I] [DecidableEq I] {e : X ≃ Fin m} {f : Y ≃ Fin n}
  {A : Matrix X Y K} {s : Deck K} (g : I ≃ Fin d)

theorem Panel.rightCopy_ok {p : Panel K} (r : p.rows = m) (c : p.cols = n)
    (h : ∀ x y, p.data (e x).val (f y).val = A x y) :
    ∀ x y, (Panel.rightCopy d p).data ((number e g) x).val ((number f g) y).val =
      (A ⊗ₖ (1:Matrix I I K)) x y := by
  rintro ⟨x,u⟩ ⟨y,v⟩
  simp only [Panel.rightCopy,r,c,number_div,number_mod,h,kronecker_apply,one_apply]
  by_cases he : u = v <;> simp [he,← Fin.ext_iff]

theorem Records.rightCopy (hd : 1 ≤ d) (h : Records e f A s) :
    Records (number e g) (number f g) (A ⊗ₖ (1:Matrix I I K)) (s.map (Panel.rightCopy d)) ∧
      (s.map (Panel.rightCopy d)).cost ≤ s.cost*d := by
  have hc : count I = d := (Fintype.card_congr g).trans (Fintype.card_fin _)
  induction h with
  | @single X Y _ _ m n e f A p r c h =>
    have hr : (Panel.rightCopy d p).rows = m*d := by simp [Panel.rightCopy,r]
    have ht : (Panel.rightCopy d p).cols = n*d := by simp [Panel.rightCopy,c]
    have he := Panel.rightCopy_ok g r c h
    refine ⟨.single hr ht he,?_⟩
    change (Deck.single (Panel.rightCopy d p)).cost ≤ _
    rw [Deck.cost_one,Deck.cost_one,Panel.cost_eq hr ht he,Panel.cost_eq r c h,nz_right,hc]
    ring_nf; omega
  | join _ _ h k =>
    rw [Deck.map_join,Deck.cost_join,Deck.cost_join,add_mul]
    refine ⟨?_,Nat.add_le_add h.2 k.2⟩
    simpa only [←mul_kronecker_mul,Matrix.one_mul] using h.1.join k.1

theorem Panel.leftCopy_ok {p : Panel K} (r : p.rows = m) (c : p.cols = n)
    (h : ∀ x y, p.data (e x).val (f y).val = A x y) :
    ∀ x y, (Panel.leftCopy d p).data ((number g e) x).val ((number g f) y).val =
      ((1:Matrix I I K) ⊗ₖ A) x y := by
  rintro ⟨u,x⟩ ⟨v,y⟩
  simp only [Panel.leftCopy,r,c,number_div,number_mod,h,kronecker_apply,one_apply]
  by_cases he : u = v <;> simp [he,← Fin.ext_iff]

theorem Records.leftCopy (hd : 1 ≤ d) (h : Records e f A s) :
    Records (number g e) (number g f) ((1:Matrix I I K) ⊗ₖ A) (s.map (Panel.leftCopy d)) ∧
      (s.map (Panel.leftCopy d)).cost ≤ s.cost*d := by
  have hc : count I = d := (Fintype.card_congr g).trans (Fintype.card_fin _)
  induction h with
  | @single X Y _ _ m n e f A p r c h =>
    have hr : (Panel.leftCopy d p).rows = d*m := by simp [Panel.leftCopy,r]
    have ht : (Panel.leftCopy d p).cols = d*n := by simp [Panel.leftCopy,c]
    have he := Panel.leftCopy_ok g r c h
    refine ⟨.single hr ht he,?_⟩
    change (Deck.single (Panel.leftCopy d p)).cost ≤ _
    rw [Deck.cost_one,Deck.cost_one,Panel.cost_eq hr ht he,Panel.cost_eq r c h,nz_left,hc]
    ring_nf; omega
  | join _ _ h k =>
    rw [Deck.map_join,Deck.cost_join,Deck.cost_join,add_mul]
    refine ⟨?_,Nat.add_le_add h.2 k.2⟩
    simpa only [←mul_kronecker_mul,Matrix.one_mul] using h.1.join k.1

end WLMI.Design
end
