import WLMI.Fallback.TraceCost
import WLMI.Algebra.Padding

/-!
# Restriction and extension of a dictionary

We add two copies of the coordinate labels. A coordinate column is a unit
vector on one side and zero on the other, so no common independent set can
use it. The eliminated coordinates record the row maps without any matrix
inversion. Repeated real labels are allowed.
-/
noncomputable section
namespace WLMI.Reduce
open Finset
variable {K : Type} [Field K] {r n m s : ℕ}

def rows (b : Fin r → Fin m) (A : Tab K r m) : Tab K r r :=
  fun i j => A i (b j)

def Coordinates (D : Tab K r m) (b : Fin r → Fin m) :=
  ∀ i j, D i (b j) = if i = j then 1 else 0

variable {A D : Tab K r m} {b : Fin r → Fin m} {F : Tab K r n}

theorem rows_exact (h : Represents D A) (hb : Coordinates D b) (e : Fin m) (i : Fin r) :
    MM.mul (rows b A) D i e = A i e := by
  unfold Coordinates at hb
  let f : Option (Fin r) → Fin m := fun o => o.elim e b
  let c : Option (Fin r) → K := fun o => o.elim (-1) (fun j => D j e)
  have h₁ : ∀ u, ∑ j, c j * D u (f j) = 0 := by
    intro u
    rw [Fintype.sum_option]
    simp [c,f,hb,mul_ite]
  have h₂ := (h _ f c).mp h₁ i
  rw [Fintype.sum_option] at h₂
  simp only [c,f,Option.elim,neg_mul,one_mul] at h₂
  rw [neg_add_eq_zero] at h₂
  exact (sum_congr rfl (fun j _ => mul_comm _ _)).trans h₂.symm

theorem rows_injective (h : Represents D A) (hb : Coordinates D b) (v : Fin r → K)
    (hv : ∀ i, ∑ j, rows b A i j * v j = 0) : ∀ j, v j = 0 := by
  unfold Coordinates at hb
  have hv' : ∀ i, ∑ j, v j * A i (b j) = 0 := fun i =>
    (sum_congr rfl fun j _ => mul_comm _ _).trans (hv i)
  intro j
  simpa [hb,mul_ite] using (h _ b v).mpr hv' j

theorem rows_rep (h : Represents D A) (hb : Coordinates D b) (F : Tab K r n) :
    Represents F (MM.mul (rows b A) F) := by
  intro J _ f c
  let v := fun j => ∑ e, c e * F j (f e)
  have he (i : Fin r) : ∑ e, c e * MM.mul (rows b A) F i (f e) =
      ∑ j, rows b A i j * v j := by
    simp only [v,MM.mul,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
  simp only [he]
  constructor
  · intro hv i
    simp [v,hv]
  · exact rows_injective h hb v

theorem zero_col (h : Represents D A) {e : Fin m} (hz : ∀ i, D i e = 0) : ∀ i, A i e = 0 := by
  simpa using (h Unit (fun _ => e) (fun _ => 1)).mp (by simp [hz])

abbrev Size (r s : ℕ) := s + (r+r)
def left (s : ℕ) (i : Fin r) : Fin (Size r s) := Fin.natAdd s (Fin.castAdd r i)
def right (s : ℕ) (i : Fin r) : Fin (Size r s) := Fin.natAdd s (Fin.natAdd r i)
def slot (r : ℕ) (e : Fin s) : Fin (Size r s) := Fin.castAdd (r+r) e

def name (f : Fin s → Fin n) (e : Fin (Size r s)) : Option (Fin n) :=
  match finSumFinEquiv.symm e with
  | .inl j => some (f j)
  | .inr _ => none

def side (f : Fin s → Fin n) (b : Fin r → Fin (Size r s)) (F : Tab K r n) :
    Tab K r (Size r s) :=
  fun i e => ((name f e).map (F i)).getD (if e = b i then 1 else 0)

def weight (r : ℕ) (f : Fin s → Fin n) (w : Wt n) : Wt (Size r s) :=
  fun e => ((name f e).map w).getD 0

def restrict (f : Fin s → Fin n) (p : Input K r n) : Input K r (Size r s) :=
  (side f (left s) p.1, side f (right s) p.2.1,weight r f p.2.2)

variable {f : Fin s → Fin n} {e : Fin (Size r s)} {g : Fin n}

@[simp] theorem name_slot (f : Fin s → Fin n) (i : Fin s) :
    name f (slot r i) = some (f i) := by simp [name,slot]
@[simp] theorem name_left (f : Fin s → Fin n) (i : Fin r) :
    name f (left s i) = none := by simp [name,left]
@[simp] theorem name_right (f : Fin s → Fin n) (i : Fin r) :
    name f (right s i) = none := by simp [name,right]

theorem coords_left (f : Fin s → Fin n) (F : Tab K r n) :
    Coordinates (side f (left s) F) (left s) := by
  intro i j
  simp [side]
  simp [left,eq_comm]

theorem coords_right (f : Fin s → Fin n) (F : Tab K r n) :
    Coordinates (side f (right s) F) (right s) := by
  intro i j
  simp [side]
  simp [right,eq_comm]

theorem distinct (i j : Fin r) : left s i ≠ right s j := by
  intro h
  have he := congrArg Fin.val h
  simp only [left,right,Fin.val_natAdd,Fin.val_castAdd] at he
  omega

theorem side_eq {b : Fin r → Fin (Size r s)} (he : name f e = some g)
    (F : Tab K r n) (i : Fin r) : side f b F i e = F i g := by simp [side,he]

theorem extended_eq {b : Fin r → Fin (Size r s)} {A : Tab K r (Size r s)}
    (h : Represents (side f b F) A) (hb : Coordinates (side f b F) b)
    (he : name f e = some g) (i : Fin r) : MM.mul (rows b A) F i g = A i e := by
  rw [← rows_exact h hb e i]
  simp only [MM.mul,side_eq he]

end WLMI.Reduce
end

/-! # Transferring labels, independence and prices to the full input -/
noncomputable section
namespace WLMI.Reduce
open Finset
variable {K : Type} [Field K] {r n s : ℕ} {D F : Tab K r n}
  {f : Fin s → Fin n} {S : Pair K r (Size r s)} {a : Lab r (Size r s)}
  {i j : Fin r} {e : Fin (Size r s)} {g : Fin n}

def labels (f : Fin s → Fin n) (a : Lab r (Size r s)) : Lab r n :=
  fun i => (a i).bind (name f)

def extend (f : Fin s → Fin n) (D F : Tab K r n) (S : Pair K r (Size r s)) : Pair K r n :=
  ((MM.mul (rows (left s) S.1.1) D,labels f S.1.2),
    (MM.mul (rows (right s) S.2.1) F,labels f S.2.2))

theorem labeled : labels f a i = some g ↔ ∃ e, a i = some e ∧ name f e = some g := by
  unfold labels
  cases a i <;> simp

theorem lift_basic {A : Tab K r (Size r s)} {b : Fin r → Fin (Size r s)}
    (h : Represents (side f b D) A) (hb : Coordinates (side f b D) b)
    (ha : Basic A a) : Basic (MM.mul (rows b A) D) (labels f a) := by
  intro i g h' j
  obtain ⟨e,he,hg⟩ := labeled.mp h'
  exact (extended_eq h hb hg j).trans (ha i e he j)

abbrev SmallValid (D F : Tab K r n) (f : Fin s → Fin n) (S : Pair K r (Size r s)) :=
  Valid (side f (left s) D) (side f (right s) F) S

theorem lift_valid (h : SmallValid D F f S) : Valid D F (extend f D F S) := by
  refine ⟨rows_rep h.left (coords_left _ _) _,rows_rep h.right (coords_right _ _) _,
    lift_basic h.left (coords_left _ _) h.ba,lift_basic h.right (coords_right _ _) h.bb,?_⟩
  ext g
  simp only [extend,mem_picked,labeled]
  constructor
  · rintro ⟨u,b,hu,he⟩
    obtain ⟨v,hv⟩ := h.mate hu
    exact ⟨v,b,hv,he⟩
  · rintro ⟨v,b,hv,he⟩
    obtain ⟨u,hu⟩ := h.back hv
    exact ⟨u,b,hu,he⟩

theorem matched_real (h : SmallValid D F f S) (hm : Matched S i j e) :
    ∃ g, name f e = some g := by
  cases he : name f e with
  | some g => exact ⟨g,rfl⟩
  | none =>
    have hl : ∃ a, e = left s a := by
      by_contra! hn
      have hz := zero_col h.left (e := e) (by intro u; simp [side,he,hn])
      have hp := h.ba _ _ hm.1 i
      simp [hz] at hp
    have hr : ∃ a, e = right s a := by
      by_contra! hn
      have hz := zero_col h.right (e := e) (by intro u; simp [side,he,hn])
      have hp := h.bb _ _ hm.2 j
      simp [hz] at hp
    obtain ⟨u,h₁⟩ := hl
    obtain ⟨v,h₂⟩ := hr
    exact (distinct u v (h₁.symm.trans h₂)).elim

theorem lift_match (h : SmallValid D F f S) (hm : Matched (extend f D F S) i j g) :
    ∃ e, Matched S i j e ∧ name f e = some g := by
  obtain ⟨e,hi,hg⟩ := labeled.mp hm.1
  obtain ⟨j',hj⟩ := h.mate hi
  have he : j = j' := (lift_valid h).bb.unique hm.2 (labeled.mpr ⟨e,hj,hg⟩)
  exact ⟨e,⟨hi,he.symm ▸ hj⟩,hg⟩

def PricesOK (A : Pair K r n) (w : Wt n) (p : Prices r) :=
  ∀ i j e, Arc A i j e → w e ≤ p.1 i + p.2 j

theorem lift_dual {w : Wt n} {v : Wt (Size r s)} {p : Prices r} {l m : ℝ}
    (h : SmallValid D F f S) (hd : Dual S v p l m)
    (hw : ∀ e g, name f e = some g → v e = w g)
    (hp : PricesOK (extend f D F S) w p) :
    Dual (extend f D F S) w p l m := by
  refine ⟨hp,?_,⟨hd.lx.1,?_⟩,⟨hd.ly.1,?_⟩⟩
  · intro i j g hm
    obtain ⟨e,he,hg⟩ := lift_match h hm
    exact (hw _ _ hg).symm.trans (hd.tight _ _ _ he)
  · intro i hi
    apply hd.lx.2
    cases h' : S.1.2 i with
    | none => rfl
    | some e =>
      obtain ⟨j,hj⟩ := h.mate h'
      obtain ⟨g,hg⟩ := matched_real h ⟨h',hj⟩
      cases (hi.symm.trans (labeled.mpr ⟨e,h',hg⟩))
  · intro j hj
    apply hd.ly.2
    cases h' : S.2.2 j with
    | none => rfl
    | some e =>
      obtain ⟨i,hi⟩ := h.back h'
      obtain ⟨g,hg⟩ := matched_real h ⟨hi,h'⟩
      cases (hj.symm.trans (labeled.mpr ⟨e,h',hg⟩))

end WLMI.Reduce
end

/-! # The four tests on all original columns -/
noncomputable section
namespace WLMI.Reduce
open Cert
variable {K : Type} [Field K] {r n s : ℕ} {f : Fin s → Fin n}
  {x : Input K r n} {z : ProofData K r (Size r s)}

def expand (f : Fin s → Fin n) (x : Input K r n) (z : ProofData K r (Size r s)) :
    ProofData K r n :=
  (((extend f x.1 x.2.1 z.1.1.1,z.1.1.2),
    (extend f x.1 x.2.1 z.1.2.1.1,z.1.2.1.2), z.1.2.2),z.2)

structure Pass (w : Wt n) (z : ProofData K r n) : Prop where
  main : PricesOK z.1.1.1 w z.1.1.2
  card : PricesOK z.1.1.1 (fun _ => 1) z.2
  low : PricesOK z.1.2.1.1 w z.1.2.1.2
  high : PricesOK z.1.2.1.1 w (z.1.2.2.getD z.1.2.1.2)

abbrev Restricted (f : Fin s → Fin n) (x : Input K r n) (z : ProofData K r (Size r s)) :=
  Complete (restrict f x).1 (restrict f x).2.1 (restrict f x).2.2 z

theorem expanded (h : Restricted f x z) (hp : Pass x.2.2 (expand f x z)) :
    Complete x.1 x.2.1 x.2.2 (expand f x z) := by
  have hw : ∀ e g, name f e = some g → (restrict f x).2.2 e = x.2.2 g :=
    fun e g he => by simp [restrict,weight,he]
  have ha : SmallValid x.1 x.2.1 f z.1.1.1 := h.inv.good.valid
  have hb : SmallValid x.1 x.2.1 f z.1.2.1.1 := h.inv.valid
  obtain ⟨l,m,hd⟩ := h.inv.good.dual
  obtain ⟨l',m',hd',hv⟩ := h.inv.lower
  refine ⟨⟨⟨lift_valid ha,⟨l,m,lift_dual ha hd hw hp.main⟩⟩,lift_valid hb,
    ⟨l',m',lift_dual hb hd' hw hp.low,hv⟩,?_⟩,
    lift_dual ha h.card (fun _ _ _ => rfl) hp.card⟩
  have hi := h.inv.higher
  have hu := hp.high
  dsimp only [expand] at hu ⊢
  cases ho : z.1.2.2 with
  | none =>
    rw [ho] at hi
    change z.1.2.1 = z.1.1 at hi
    rw [hi]
  | some q =>
    rw [ho] at hi hu
    obtain ⟨a,b,hq,h₀⟩ := hi
    exact ⟨a,b,lift_dual hb hq hw hu,h₀⟩

/-- For both price systems (unit and original weights) every nonzero
pair of transformed entries must be covered by one retained column. -/
def Covers (x : Input K r n) (f : Fin s → Fin n) : Prop :=
  ∀ (U V : Tab K r r) (i j : Fin r) (e : Fin n),
    MM.mul U x.1 i e ≠ 0 → MM.mul V x.2.1 j e ≠ 0 →
    ∃ a, x.2.2 e ≤ x.2.2 (f a) ∧
      MM.mul U x.1 i (f a) ≠ 0 ∧ MM.mul V x.2.1 j (f a) ≠ 0

theorem covered_ok (hc : Covers x f) {S : Pair K r (Size r s)}
    (ha : SmallValid x.1 x.2.1 f S)
    {w : Wt n} {v : Wt (Size r s)} {p : Prices r} {l m : ℝ}
    (h : Dual S v p l m)
    (hw : ∀ e a, x.2.2 e ≤ x.2.2 (f a) → w e ≤ v (slot r a)) :
    PricesOK (extend f x.1 x.2.1 S) w p := by
  intro i j e he
  obtain ⟨a,hg,hi,hj⟩ := hc _ _ i j e he.1 he.2
  rw [extended_eq ha.left (coords_left f x.1) (name_slot f a)] at hi
  rw [extended_eq ha.right (coords_right f x.2.1) (name_slot f a)] at hj
  exact (hw e a hg).trans (h.bound i j _ ⟨hi,hj⟩)

theorem passes (hc : Covers x f) (h : Restricted f x z) :
    Pass x.2.2 (expand f x z) := by
  have hw : ∀ e a, x.2.2 e ≤ x.2.2 (f a) → x.2.2 e ≤ (restrict f x).2.2 (slot r a) :=
    fun e a h => by simpa [restrict,weight] using h
  have ha : SmallValid x.1 x.2.1 f z.1.1.1 := h.inv.good.valid
  have hb : SmallValid x.1 x.2.1 f z.1.2.1.1 := h.inv.valid
  obtain ⟨l,m,hd⟩ := h.inv.good.dual
  obtain ⟨l',m',hd',hv⟩ := h.inv.lower
  refine ⟨covered_ok hc ha hd hw, covered_ok hc ha h.card (fun _ _ _ => le_rfl),
    covered_ok hc hb hd' hw,?_⟩
  dsimp only [expand]
  have hi := h.inv.higher
  cases ho : z.1.2.2 with
  | none => exact covered_ok hc hb hd' hw
  | some q =>
    rw [ho] at hi
    obtain ⟨a,b,hq,_⟩ := hi
    exact covered_ok hc hb hq hw

end WLMI.Reduce
end

/-!
# A global set of at most r² indispensable real columns

The definition by linear separating forms avoids choosing a particular
elimination schedule for the proof. It is used in the analysis only.
-/
noncomputable section
namespace WLMI.Reduce
open Finset
variable {K : Type} [Field K] {r n m : ℕ}

abbrev Vector (K : Type) (d : ℕ) := Fin d → K
abbrev Form (K : Type) [Field K] (d : ℕ) := (Vector K d) →ₗ[K] K
abbrev Priority (n : ℕ) := Lex (ℝ × Fin n)

/-- Larger index breaks ties, consistently in every block. -/
def rankKey (w : Wt n) (e : Fin n) : Priority n := toLex (w e,e)

theorem rank_inj (w : Wt n) : Function.Injective (rankKey w) :=
  fun _ _ h => congrArg (fun p : Priority n => (ofLex p).2) h

theorem rank_weight {w : Wt n} {e g : Fin n} (h : rankKey w e ≤ rankKey w g) :
    w e ≤ w g := (Prod.Lex.le_iff.mp h).elim le_of_lt fun h => le_of_eq h.1

def tensor (x : Input K r n) (e : Fin n) : Vector K (r*r) :=
  fun u => x.1 (finProdFinEquiv.symm u).1 e * x.2.1 (finProdFinEquiv.symm u).2 e

def separate (x : Input K r n) (e : Fin n) (L : Form K (r*r)) : Prop :=
  L (tensor x e) ≠ 0 ∧ ∀ g, rankKey x.2.2 e < rankKey x.2.2 g → L (tensor x g) = 0

open Classical in
def core (x : Input K r n) := univ.filter fun e => ∃ L, separate x e L

@[simp] theorem in_core {x : Input K r n} {e : Fin n} :
    e ∈ core x ↔ ∃ L, separate x e L := by simp [core]

theorem core_independent (x : Input K r n) :
    LinearIndependent K (fun i : core x => tensor x i.val) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc e
  by_contra he
  let s := univ.filter fun i => c i ≠ 0
  obtain ⟨i,hi,hmin⟩ := exists_min_image s (fun i => rankKey x.2.2 i.val)
    ⟨e,mem_filter.mpr ⟨mem_univ _,he⟩⟩
  obtain ⟨L,hn,hz⟩ := in_core.mp i.property
  have h := congrArg L hc
  rw [map_sum,map_zero] at h
  rw [sum_eq_single i] at h
  · rw [map_smul,smul_eq_mul] at h
    exact (mul_ne_zero (mem_filter.mp hi).2 hn) h
  · intro j hj hji
    rw [map_smul,smul_eq_mul]
    by_cases h₀ : c j = 0
    · exact mul_eq_zero_of_left h₀ _
    · have hlt := lt_of_le_of_ne (hmin j (mem_filter.mpr ⟨hj,h₀⟩))
        (fun heq => hji (Subtype.ext (rank_inj _ heq.symm)))
      exact mul_eq_zero_of_right _ (hz j.val hlt)
  · simp

theorem core_size (x : Input K r n) : (core x).card ≤ r*r := by
  simpa only [Module.finrank_pi,Fintype.card_fin,Fintype.card_coe] using
    (core_independent x).fintype_card_le_finrank

def evaluate (a b : Fin r → K) : Form K (r*r) where
  toFun v := ∑ i, ∑ j, a i * b j * v (finProdFinEquiv (i,j))
  map_add' v w := by simp [mul_add,sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem evaluate_eq (x : Input K r n) (U V : Tab K r r) (i j : Fin r) (e : Fin n) :
    evaluate (U i) (V j) (tensor x e) = MM.mul U x.1 i e * MM.mul V x.2.1 j e := by
  simp only [evaluate,LinearMap.coe_mk,AddHom.coe_mk,tensor,Equiv.symm_apply_apply,MM.mul,
    sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

theorem core_covers {x : Input K r n} {f : Fin m → Fin n}
    (hf : ∀ e ∈ core x, ∃ a, f a = e) : Covers x f := by
  classical
  intro U V i j e hi hj
  let L := evaluate (U i) (V j)
  have he : L (tensor x e) ≠ 0 := by unfold L; rw [evaluate_eq]; exact mul_ne_zero hi hj
  let s := univ.filter fun g => L (tensor x g) ≠ 0
  have hes : e ∈ s := mem_filter.mpr ⟨mem_univ _,he⟩
  obtain ⟨g,hg,hmax⟩ := exists_max_image s (rankKey x.2.2) ⟨e,hes⟩
  have hn := (mem_filter.mp hg).2
  have hsep : separate x g L := by
    refine ⟨hn,fun u hu => ?_⟩
    by_contra hu'
    exact hu.not_ge (hmax u (mem_filter.mpr ⟨mem_univ _,hu'⟩))
  obtain ⟨a,ha⟩ := hf _ (in_core.mpr ⟨L,hsep⟩)
  unfold L at hn
  rw [evaluate_eq] at hn
  refine ⟨a,?_⟩
  rw [ha]
  exact ⟨rank_weight (hmax e hes),left_ne_zero_of_mul hn,right_ne_zero_of_mul hn⟩

end WLMI.Reduce
end

/-! # Testing all price inequalities by two linear scans per column -/
noncomputable section
namespace WLMI.Reduce
open Cert Model Model.Build
variable {K X : Type} [Field K] [DecidableEq K] {r n s a b : ℕ}

def every (f : Fin n → Bool) :=
  (List.finRange n).foldr (fun i y => if f i then y else false) true

theorem every_true (f : Fin n → Bool) : every f = true ↔ ∀ i, f i = true := by
  suffices ∀ xs : List (Fin n), xs.foldr (fun i y => if f i then y else false) true =
      true ↔ ∀ i ∈ xs, f i = true by simpa [every] using this (List.finRange n)
  intro xs
  induction xs with
  | nil => simp
  | cons i xs ih =>
    rw [List.foldr_cons,List.forall_mem_cons,← ih]
    cases f i <;> simp

def everyCode {f : X → Fin n → Bool} (p : Build K (fun z : X × Fin n => f z.1 z.2) a) :
    Build K (fun x => every (f x)) (3+n*(a+15)) := by
  apply limit
  · unfold every
    apply fold (g := fun x i y => if f x i then y else false) (atom .yes)
    exact branch (((atom .fst).pair (atom .snd).proj₁).seq p)
      (atom .snd).proj₂ (atom .no)
  · norm_num; ring_nf; exact le_rfl

def both {f g : X → Bool} (p : Build K f a) (q : Build K g b) :
    Build K (fun x => f x && g x) (a+1+max b 2) :=
  (branch p q (atom .no)).equal (fun x => by cases f x <;> rfl)

def least (A : Tab K r n) (p : Wt r) (e : Fin n) :=
  scan fun i => if A i e = 0 then none else Option.some (price (p i),i)

theorem least_le {A : Tab K r n} (p : Wt r) {e : Fin n} {i : Fin r} (h : A i e ≠ 0) :
    ∃ z, least A p e = some z ∧ real z.1 ≤ p i := by
  obtain ⟨z,hz,hu⟩ := scan_le
    (f := fun j => if A j e = 0 then none else Option.some (price (p j),j))
    (z := (price (p i), i)) (i := i) (by simp [h])
  exact ⟨_,hz,real_mono hu⟩

theorem least_mem {A : Tab K r n} {p : Wt r} {e : Fin n} {z : Key × Fin r}
    (h : least A p e = some z) : A z.2 e ≠ 0 ∧ real z.1 = p z.2 := by
  obtain ⟨i,hi⟩ := scan_mem h
  split at hi
  · contradiction
  · cases hi; exact ⟨by assumption,rfl⟩

def test (S : Pair K r n) (w : Wt n) (p : Prices r) (e : Fin n) : Bool :=
  ((least S.1.1 p.1 e).map fun x => ((least S.2.1 p.2 e).map fun y =>
    decide (w e ≤ real x.1 + real y.1)).getD true).getD true

def check (S : Pair K r n) (w : Wt n) (p : Prices r) : Bool := every (test S w p)

theorem check_true (S : Pair K r n) (w : Wt n) (p : Prices r) :
    check S w p = true ↔ PricesOK S w p := by
  rw [check,every_true]
  constructor
  · intro h i j e he
    obtain ⟨x,hx,hi⟩ := least_le p.1 he.1
    obtain ⟨y,hy,hj⟩ := least_le p.2 he.2
    exact le_trans (b := real x.1 + real y.1)
      (by simpa [test,hx,hy] using h e) (add_le_add hi hj)
  · intro h e
    unfold test
    cases h₁ : least S.1.1 p.1 e with
    | none => rfl
    | some x =>
      cases h₂ : least S.2.1 p.2 e with
      | none => rfl
      | some y =>
        obtain ⟨hi,hx⟩ := least_mem h₁
        obtain ⟨hj,hy⟩ := least_mem h₂
        simpa [hx,hy] using h x.2 y.2 e ⟨hi,hj⟩

def verify (w : Wt n) (z : ProofData K r n) : Bool :=
  check z.1.1.1 w z.1.1.2 &&
  check z.1.1.1 (fun _ => 1) z.2 &&
  check z.1.2.1.1 w z.1.2.1.2 &&
  check z.1.2.1.1 w (z.1.2.2.getD z.1.2.1.2)

theorem verify_true (w : Wt n) (z : ProofData K r n) :
    verify w z = true ↔ Pass w z := by
  simp only [verify,Bool.and_eq_true,check_true]
  exact ⟨fun ⟨⟨⟨a,b⟩,c⟩,d⟩ => ⟨a,b,c,d⟩, fun h => ⟨⟨⟨h.main,h.card⟩,h.low⟩,h.high⟩⟩

def certify (f : Fin s → Fin n) (x : Input K r n) : Option (Output r n) :=
  let z := expand f x (generate (restrict f x))
  if verify x.2.2 z then Option.some (answer z) else none

theorem certify_safe {x : Input K r n} {f : Fin s → Fin n} {y : Output r n}
    (h : certify f x = some y) : Correct x y := by
  dsimp only [certify] at h
  split at h
  · rename_i hp
    cases h
    exact (expanded (f := f) (x := x) (generated _) ((verify_true _ _).mp hp)).correct
  · contradiction

theorem certify_ok {x : Input K r n} {f : Fin s → Fin n} (hc : Covers x f) :
    certify f x ≠ none := by
  have hp := (verify_true _ _).mpr (passes hc (generated (restrict f x)))
  simp [certify,hp]

end WLMI.Reduce
end
