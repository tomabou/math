import WLMI.Circuits.DeckCopies
import WLMI.Circuits.UniformStep

/-! # Embedding rectangular layers into a common square -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open Weave Filter Function Finset
open scoped Classical

open Matrix
variable {K : Type} [Field K] {x y z i j k m n d a b t H L N : ℕ}

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
  {e : X ≃ Fin m} {f : Y ≃ Fin n} {g : Z ≃ Fin k}
  {A : Matrix X Y K} {B : Matrix Y Z K} {M T : Sq K H}
  {p : Panel K} {s : Deck K}

def extend (e : X ≃ Fin m) (h : m ≤ H) (x : X) := (e x).castLE h

theorem extend_inj (e : X ≃ Fin m) (h : m ≤ H) : Injective (extend e h) :=
  (Fin.castLE_injective h).comp e.injective

theorem extend_range (e : X ≃ Fin m) (h : m ≤ H) (i : Fin H)
    (g : i ∉ Set.range (extend e h)) : m ≤ i.val := by
  by_contra! he
  exact g ⟨e.symm ⟨i,he⟩,by simp [extend]⟩

structure Filled (e : X ≃ Fin m) (f : Y ≃ Fin n) (A : Matrix X Y K) (M : Sq K H) : Prop where
  rows : m ≤ H
  cols : n ≤ H
  same : ∀ x y, M (extend e rows x) (extend f cols y) = A x y
  high : ∀ (i j : Fin H), m ≤ i.val → M i j = 0
  far : ∀ (i j : Fin H), n ≤ j.val → M i j = 0

theorem Filled.mul (h : Filled e f A M) (q : Filled f g B T) :
    Filled e g (A*B) (M*T) := by
  refine ⟨h.rows,q.cols,?_,?_,?_⟩
  · intro x z
    rw [Matrix.mul_apply,Matrix.mul_apply]
    symm
    apply Fintype.sum_of_injective _ (extend_inj f h.cols)
    · intro i hi; rw [h.far _ i (extend_range f _ i hi),zero_mul]
    · intro y; rw [h.same,q.same]
  · intro i j hi
    rw [Matrix.mul_apply]
    exact sum_eq_zero fun u _ => by rw [h.high i u hi,zero_mul]
  · intro i j hj
    rw [Matrix.mul_apply]
    exact sum_eq_zero fun u _ => by rw [q.far u j hj,mul_zero]

theorem Filled.nonzero (h : Filled e f A M) : nz M = nz A := by
  unfold nz
  symm
  apply Fintype.sum_of_injective _ (extend_inj e h.rows)
  · intro i hi
    exact sum_eq_zero fun j _ => by simp [h.high i j (extend_range e _ i hi)]
  intro x
  apply Fintype.sum_of_injective _ (extend_inj f h.cols)
  · intro j hj; simp [h.far _ j (extend_range f _ j hj)]
  · intro y; rw [h.same]

def Panel.read (p : Panel K) (i j : ℕ) : K :=
  if i < p.rows then (if j < p.cols then p.data i j else 0) else 0

def Panel.enlarge (p : Panel K) (H : ℕ) : Sq K H :=
  Matrix.of fun i j => p.read i j

theorem Panel.filled (ha : p.rows = m) (hb : p.cols = n)
    (h : ∀ x y, p.data (e x).val (f y).val = A x y) (hs : p.cost ≤ H) :
    Filled e f A (p.enlarge H) := by
  have hc := hs
  unfold Panel.cost at hc
  refine ⟨by omega,by omega,?_,?_,?_⟩
  · intro x y; simp [enlarge,read,extend,ha,hb,(e x).isLt,(f y).isLt,h]
  · intro i j hi; simp [enlarge,read,ha,not_lt.mpr hi]
  · intro i j hj; simp [enlarge,read,hb,not_lt.mpr hj]

theorem Panel.sparse (hs : p.cost ≤ H) : nz (p.enlarge H) ≤ H := by
  let A : Matrix (Fin p.rows) (Fin p.cols) K := Matrix.of fun i j => p.data i j
  have h := Panel.filled (e:=Equiv.refl _) (f:=Equiv.refl _) (A:=A)
    rfl rfl (fun _ _ => rfl) hs
  rw [h.nonzero]
  exact (Nat.le_add_left (nz A) _).trans hs

end WLMI.Design
end

/-! # Dense action and sparsity of a padded stack -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open Weave Filter Function Finset
open scoped Classical

open Matrix
variable {K : Type} [Field K] {x y z i j k m n d a b t H L N : ℕ}

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
  {e : X ≃ Fin m} {f : Y ≃ Fin n} {g : Z ≃ Fin k}
  {A : Matrix X Y K} {B : Matrix Y Z K} {M T : Sq K H}
  {p : Panel K} {s : Deck K}

variable {u v : ℕ → Sq K H}

theorem compose_equal (h : ∀ i < k, u i = v i) : compose u k = compose v k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [compose,compose,ih (fun i hi => h i (by omega)),h k (by omega)]

theorem compose_add (P : ℕ → Sq K H) (m n : ℕ) :
    compose P (m+n) = compose P m * compose (fun i => P (m+i)) n := by
  induction n with
  | zero => simp [compose]
  | succ n ih => rw [←Nat.add_assoc,compose,ih,compose,mul_assoc]

def Deck.product (s : Deck K) (H : ℕ) :=
  compose (fun k => (s.layer k).enlarge H) s.len

theorem Deck.product_join (p q : Deck K) (H : ℕ) :
    (p.join q).product H = p.product H * q.product H := by
  unfold product
  rw [show (p.join q).len = p.len + q.len from rfl,compose_add]
  exact congrArg₂ (· * ·)
    (compose_equal fun i hi => by simp [join,hi])
    (compose_equal fun i _ => by simp [join])

theorem Records.filled (h : Records e f A s) (hs : s.cost ≤ H) :
    Filled e f A (s.product H) := by
  induction h with
  | single r c h =>
    rw [Deck.cost_one] at hs
    simpa [Deck.product,Deck.single,compose] using Panel.filled r c h hs
  | join _ _ ih ig =>
    rw [Deck.cost_join] at hs
    rw [Deck.product_join]
    exact (ih (by omega)).mul (ig (by omega))

def Deck.read (s : Deck K) (k i j : ℕ) : K :=
  if k < s.len then (s.layer k).read i j else delta i j

def Deck.package (s : Deck K) (N : ℕ) : Fin N → Tab K N N := fun k i j => s.read k i j
def Panel.package (p : Panel K) (N : ℕ) : Tab K N N := fun i j => p.read i j

theorem addr_val {hn : 0 < N} (h : i < N) : (addr hn i).val = i :=
  by simp [addr,h]

theorem Panel.pack_ok (hn : 0 < N) (h : H ≤ N) (p : Panel K) :
    square H hn (p.package N) = p.enlarge H := by
  ext i j
  simp only [square,enlarge,of_apply,package,addr_val (i.isLt.trans_le h),addr_val (j.isLt.trans_le h)]

theorem Deck.at_layer (hn : 0 < N) (h : H ≤ N) (hi : i < N) (s : Deck K) :
    plates H hn (s.package N) i =
      if i < s.len then (s.layer i).enlarge H else 1 := by
  ext j k
  simp only [plates,package,square,of_apply,addr_val hi,addr_val (j.isLt.trans_le h),
    addr_val (k.isLt.trans_le h),read]
  split
  · rfl
  · simp [Matrix.one_apply,delta,Fin.ext_iff]

theorem Deck.layers (hn : 0 < N) (h : H ≤ N) (hs : s.len ≤ L) (hl : L ≤ N) :
    compose (plates H hn (s.package N)) L = s.product H := by
  induction L,hs using Nat.le_induction with
  | base =>
    refine compose_equal fun i hi => ?_
    rw [at_layer hn h (hi.trans_le hl),ite_eq_left hi]
  | succ n h₀ ih =>
    rw [compose,ih (by omega),at_layer hn h hl,ite_eq_right (not_lt.mpr h₀),mul_one]

theorem Deck.sparse (hn : 0 < N) (h : H ≤ N) (hs : s.cost ≤ H) (hl : L ≤ N) :
    Affordable H hn (s.package N) L := by
  intro i
  rw [at_layer hn h (i.isLt.trans_le hl)]
  split
  · rename_i e
    apply Panel.sparse
    exact (single_le_sum (f:=fun k => (s.layer k).cost) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr e)).trans hs
  · exact (nz_row id (fun i j h => by simp [Ne.symm (show j ≠ i from h)])).trans_eq
      (Fintype.card_fin _)

end WLMI.Design
end

/-! # Uniform generation of padded candidates -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open Weave Filter Function Finset
open scoped Classical
variable {C D : Scope} {m n d a b : ℕ → ℕ}
variable {U V W T : Band}
open Matrix
open scoped Kronecker
variable {s q : ∀ p : Stage, Deck p.K}
  {A : Mat U V} {B : Mat V W} {E : Mat V T}

variable {i j k : C.Aux}

theorem Drawn.take (h : Drawn s) (hi : NatG C i) (hj : NatG C j) (hk : NatG C k) :
    KG C (fun p x => ((s p).layer (i p x)).read (j p x) (k p x)) :=
  Gen.ite (hj.lt (h.rows hi)) (Gen.ite (hk.lt (h.cols hi)) (h.data hi hj hk) KG.zero) KG.zero

theorem Drawn.read (h : Drawn s) (hi : NatG C i) (hj : NatG C j) (hk : NatG C k) :
    KG C (fun p x => (s p).read (i p x) (j p x) (k p x)) :=
  Gen.ite (hi.lt h.len) (h.take hi hj hk) (Gen.classicalIf (hj.eq hk) KG.one KG.zero)

theorem Drawn.package (h : Drawn s) :
    Gen C (.tab tableTy) (fun p _ => (s p).package p.N) := by
  refine Gen.table (Gen.table (Gen.table ?_))
  exact h.read (Gen.each (Gen.each (NatG.index _) _) _)
    (Gen.each (NatG.index _) _) (NatG.index _)

theorem Entries.package (h : Entries A) :
    Gen C tableTy (fun p _ => (panel A p).package p.N) := by
  refine Gen.table (Gen.table ?_)
  exact (Drawn.flat h).take (NatG.const 0) (Gen.each (NatG.index _) _) (NatG.index _)

variable {K : Type} [Field K]

def compile (x y H : ℕ) (s : Deck K) (V W : Panel K) (N : ℕ) : Recipe K N :=
  ((x,y,H),s.package N,V.package N,W.package N)

variable {x y H : ℕ → ℕ}

theorem generate (hx : Expo x) (hy : Expo y) (hh : Expo H)
    (g : Drawn s) (hb : Entries B) (he : Entries E) :
    Gen C recipe (fun p _ => compile (x p.t) (y p.t) (H p.t) (s p) (panel B p) (panel E p) p.N) :=
  ((Gen.pair (NatG.slot hx) (Gen.pair (NatG.slot hy) (NatG.slot hh))).pair
    (g.package.pair (hb.package.pair he.package)))

end WLMI.Design
end

/-! # From recorded linear maps to the exact acceptance condition -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open Weave Filter Function Finset
open scoped Classical

open Matrix
variable {K : Type} [Field K] {x y z i j k m n d a b t H L N : ℕ}

variable {r q : ℕ} {A : Matrix (Fin r) (Fin x × Fin y) K}
  {B : Matrix (Fin r) (Fin y × Fin z) K} {W : Matrix (Fin r) (Fin x × Fin z) K}
  {s : Deck K} {V Z : Panel K}

structure Describes (P : Panel K) (A : Matrix (Fin r) (Fin x × Fin y) K) : Prop where
  rows : P.rows = r
  cols : P.cols = x*y
  data : ∀ (i : Fin r) (j : Fin x × Fin y), P.data i.val (finProdFinEquiv j).val = A i j

theorem Describes.pair (h : Describes V A) (hi : r ≤ H) (hj : x*y ≤ H)
    (i : Fin r) (j : Fin x) (k : Fin y) :
    V.enlarge H (i.castLE hi) (insidePair hj j k) = A i (j,k) := by
  change V.read i.val (finProdFinEquiv (j,k)).val = _
  rw [Panel.read,h.rows,h.cols,ite_eq_left i.isLt,ite_eq_left (finProdFinEquiv _).isLt,h.data]

def Exact (A : Matrix (Fin r) (Fin x × Fin y) K) (B : Matrix (Fin r) (Fin y × Fin z) K)
    (W : Matrix (Fin r) (Fin x × Fin z) K) : Prop :=
  ∀ (i : Fin x) (j j' : Fin y) (k : Fin z) (i' : Fin x) (k' : Fin z),
    delta j j' * delta i i' * delta k k' = ∑ v, A v (i,j) * B v (j',k) * W v (i',k')

theorem exact_filled (hxy : x*y ≤ H) (hyz : y*z ≤ H) (hxz : x*z ≤ H)
    (h : Exact A B W) (ha : Records (Equiv.refl _) finProdFinEquiv A s)
    (hs : s.cost ≤ H) (hb : Describes V B) (hw : Describes Z W) :
    IsProduct hxy hyz hxz (s.product H) (V.enlarge H) (Z.enlarge H) := by
  have g := ha.filled hs
  intro i j j' k i' k'
  rw [h i j j' k i' k']
  symm
  apply Fintype.sum_of_injective _ (extend_inj (Equiv.refl _) g.rows)
  · intro u hu
    rw [g.high _ _ (extend_range _ _ _ hu),zero_mul,zero_mul]
  · intro v
    have e := g.same v (i,j)
    change s.product H (v.castLE g.rows) (insidePair hxy i j) = _ at e
    change _ = s.product H (v.castLE g.rows) _ * V.enlarge H (v.castLE g.rows) _ *
      Z.enlarge H (v.castLE g.rows) _
    rw [e,hb.pair,hw.pair]

theorem accepted (hn : 0 < N) (box : FitsBox x y H N (a,b,z,L,q))
    (h : Exact A B W) (ha : Records (Equiv.refl _) finProdFinEquiv A s)
    (hs : s.cost ≤ H) (hl : s.len ≤ L) (hb : Describes V B) (hw : Describes Z W) :
    Valid hn (a,b,z,L,q) (compile x y H s V Z N) := by
  have e : H ≤ N := box.2.2.2.2.2.2.2.2.2.1
  have f : L ≤ N := box.2.2.2.2.2.2.2.2.2.2
  refine ⟨box,Deck.sparse hn e hs f,?_⟩
  simp only [compile,Deck.layers hn e hl f,Panel.pack_ok hn e]
  exact exact_filled _ _ _ h ha hs hb hw

end WLMI.Design
end
