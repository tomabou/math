import PfaffianRecognition.Graph
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Fintype.Sort
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Fintype.BigOperators

/-!
# Agreement with the usual Pfaffian signs

List the matching edges by their input indices, with the smaller endpoint
first in each pair. The concatenated list is a permutation. Its sign,
computed with mathlib's permutation sign, times the product of the edge
signs is the signed coefficient of the matching in the Pfaffian.
-/
noncomputable section
set_option autoImplicit false
namespace Pfaffian

variable {n m : ℕ} {G : Graph n m} {σ : Perm n}

def pm (u : Bit) : ℤˣ := if u = 0 then 1 else -1

@[simp] lemma pm_zero : pm 0 = 1 := if_pos rfl
@[simp] lemma pm_one : pm 1 = -1 := if_neg one_ne_zero

lemma pm_add (a b : Bit) : pm (a+b) = pm a * pm b := by
  rcases binary a with rfl|rfl <;> rcases binary b with rfl|rfl <;>
    simp [CharTwo.add_self_eq_zero]

lemma pm_injective : Function.Injective pm := by
  intro a b
  rcases binary a with rfl|rfl <;> rcases binary b with rfl|rfl <;>
    simp

lemma pm_sum {ι : Type} (s : Finset ι) (f : ι → Bit) :
    pm (∑ i ∈ s, f i) = ∏ i ∈ s, pm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s a ih => rw [Finset.sum_insert a,Finset.prod_insert a,pm_add,ih]

def invBit (i j : Fin n) : Bit := if i < j then 0 else 1

def inversions {ι : Type} [Fintype ι] [LinearOrder ι] (a : ι → Fin n) : Bit :=
  ∑ i, ∑ j, if i < j then invBit (a i) (a j) else 0

lemma permutation_sign (π : Perm n) : π.sign = pm (inversions π) := by
  rw [Equiv.Perm.sign_eq_prod_prod_Ioi,inversions,pm_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Finset.sum_filter,Finset.filter_lt_eq_Ioi,pm_sum]
  apply Finset.prod_congr rfl
  intro j _
  unfold invBit
  split <;> simp

lemma ordered_sign {ι : Type} [Fintype ι] [LinearOrder ι]
    (a : ι ≃ Fin n) (o : Fin n ≃o ι) :
    Equiv.Perm.sign (o.toEquiv.trans a) = pm (inversions a) := by
  rw [permutation_sign]
  congr 1
  unfold inversions
  apply Fintype.sum_equiv o.toEquiv
  intro i
  apply Fintype.sum_equiv o.toEquiv
  intro j
  simp

abbrev Chosen (G : Graph n m) (σ : Perm n) := {e : Fin m // Uses G σ e}
abbrev Positions (G : Graph n m) (σ : Perm n) := Chosen G σ ×ₗ Fin 2

def endpoint (G : Graph n m) (e : Fin m) (k : Fin 2) : Fin n :=
  if k = 0 then (G e).1 else (G e).2

def label (G : Graph n m) (σ : Perm n) (i : Positions G σ) : Fin n :=
  endpoint G (ofLex i).1.val (ofLex i).2

lemma labels_bijective (h : Simple G) (p : Perfect G σ) : Function.Bijective (label G σ) := by
  constructor
  · intro i j
    obtain ⟨⟨e,k⟩,rfl⟩ := toLex.surjective i
    obtain ⟨⟨f,l⟩,rfl⟩ := toLex.surjective j
    change endpoint G e.val k = endpoint G f.val l → _
    intro eq
    have t : e = f := by
      apply Subtype.ext
      by_contra ne
      apply p.disjoint h e.property f.property
      refine ⟨ne,?_⟩
      unfold endpoint at eq
      split at eq <;> split at eq <;> tauto
    subst f
    have ne := h.endpoints e.val
    fin_cases k <;> fin_cases l <;> simp [endpoint,ne,ne.symm] at *
  · intro i
    obtain ⟨e,j⟩ := p.2 i
    let k : Chosen G σ := ⟨e,p.used j⟩
    rcases j with a|a
    · exact ⟨toLex (k,0),show (G e).1 = i by simp [a]⟩
    · exact ⟨toLex (k,1),show (G e).2 = i by simp [a]⟩

def listing (h : Simple G) (p : Perfect G σ) : Positions G σ ≃ Fin n :=
  Equiv.ofBijective _ (labels_bijective h p)

/-- The permutation in the Pfaffian expansion, in edge-list order. -/
def matchingPerm (h : Simple G) (p : Perfect G σ) : Perm n :=
  let e := listing h p
  let o := monoEquivOfFin _ ((Fintype.card_congr e).trans (Fintype.card_fin n))
  o.toEquiv.trans e

theorem matchingPerm_sign (h : Simple G) (p : Perfect G σ) :
    (matchingPerm h p).sign = pm (inversions (label G σ)) :=
  ordered_sign (listing h p) (monoEquivOfFin _
    ((Fintype.card_congr (listing h p)).trans (Fintype.card_fin n)))

private def crossing (G : Graph n m) (e f : Fin m) : Bit :=
  if Cross G e f then 1 else 0

/-- Of the six possible interleavings of two pairs, the two interlaced
ones have odd inversion parity. -/
private lemma four_comparisons (h : Simple G) (p : Perfect G σ)
    (e f : Chosen G σ) (ne : e ≠ f) :
    (invBit (G e).1 (G f).1 + invBit (G e).1 (G f).2) +
    (invBit (G e).2 (G f).1 + invBit (G e).2 (G f).2) =
    crossing G e f + crossing G f e := by
  have a := h.ordered e
  have b := h.ordered f
  have d := p.disjoint h e.property f.property
  have t : e.val ≠ f.val := fun eq => ne (Subtype.ext eq)
  unfold Clash at d
  unfold invBit crossing Cross
  split_ifs <;> first | rfl | exfalso; omega

private def pairInversions (e f : Chosen G σ) : Bit :=
  ∑ k : Fin 2, ∑ l : Fin 2, if toLex (e,k) < toLex (f,l) then
    invBit (endpoint G e k) (endpoint G f l) else 0

private lemma pair_count (h : Simple G) (p : Perfect G σ) (e f : Chosen G σ) :
    pairInversions e f = if e < f then crossing G e f + crossing G f e else 0 := by
  rcases lt_trichotomy e f with lt|rfl|gt
  · simp only [pairInversions,Prod.Lex.toLex_lt_toLex,lt,true_or,if_true,Fin.sum_univ_two]
    exact four_comparisons h p e f lt.ne
  · simp [pairInversions,Prod.Lex.toLex_lt_toLex,Fin.sum_univ_two,invBit,endpoint,h.ordered]
  · simp [pairInversions,Prod.Lex.toLex_lt_toLex,gt.not_gt,gt.ne']

private lemma sum_pairs (G : Graph n m) (σ : Perm n) :
    inversions (label G σ) = ∑ e : Chosen G σ, ∑ f : Chosen G σ, pairInversions e f := by
  have splitSum (a : Positions G σ → Bit) :
      ∑ i, a i = ∑ e, ∑ k, a (toLex (e,k)) :=
    (toLex.sum_comp a).symm.trans (Fintype.sum_prod_type _)
  unfold inversions
  rw [splitSum]
  apply Finset.sum_congr rfl
  intro e _
  simp_rw [splitSum]
  rw [Finset.sum_comm]
  rfl

private lemma two_orders {ι : Type} [Fintype ι] [LinearOrder ι] (c : ι → ι → Bit)
    (diag : ∀ e, c e e = 0) :
    (∑ e, ∑ f, if e < f then c e f + c f e else 0) = ∑ e, ∑ f, c e f := by
  have t (e f : ι) : (if e < f then c e f + c f e else 0) =
      (if e < f then c e f else 0) + (if e < f then c f e else 0) := by
    split <;> simp
  simp only [t,Finset.sum_add_distrib]
  conv_lhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro f _
  rcases lt_trichotomy e f with a|rfl|a
  · simp [a,a.not_gt]
  · simp [diag]
  · simp [a,a.not_gt]

lemma sum_chosen (G : Graph n m) (σ : Perm n) (a : Fin m → Bit) :
    ∑ e : Chosen G σ, a e = ∑ e, if Uses G σ e then a e else 0 := by
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype _ (p := Uses G σ) (fun _ => by simp) _).symm

theorem inversions_eq (h : Simple G) (p : Perfect G σ) :
    inversions (label G σ) = cr G σ := by
  rw [sum_pairs]
  simp_rw [pair_count h p]
  rw [two_orders (fun e f : Chosen G σ => crossing G e f)
    (by intro e; simp [crossing,Cross])]
  rw [sum_chosen G σ (fun e => ∑ f : Chosen G σ, crossing G e f)]
  unfold cr
  apply Finset.sum_congr rfl
  intro e _
  rw [sum_chosen]
  by_cases a : Uses G σ e
  · simp only [a,if_true,true_and,crossing]
    apply Finset.sum_congr rfl
    intro f _
    by_cases b : Uses G σ f <;> simp [b]
  · simp [a]

/-- The actual unit in the integer Pfaffian term. The orientation bit for
an edge is true exactly when it points towards its smaller endpoint. -/
def termSign (h : Simple G) (p : Perfect G σ) (b : Direction m) : ℤˣ :=
  (matchingPerm h p).sign * ∏ e : Chosen G σ, if b e then (-1 : ℤˣ) else 1

theorem termSign_eq (h : Simple G) (p : Perfect G σ) (b : Direction m) :
    termSign h p b = pm (parity G σ b) := by
  rw [termSign,matchingPerm_sign,inversions_eq h p,parity,pm_add,
    ← sum_chosen G σ (fun e => digit (b e)),pm_sum]
  congr 1
  apply Finset.prod_congr rfl
  intro e _
  cases b e <;> simp

def EqualSigns (h : Simple G) (b : Direction m) : Prop :=
  ∀ σ τ, ∀ (p : Perfect G σ) (q : Perfect G τ), termSign h p b = termSign h q b

theorem pfaffian_iff_signs (h : Simple G) (b : Direction m) :
    IsPfaffian G b ↔ EqualSigns h b := by
  simp only [IsPfaffian,EqualSigns,termSign_eq,pm_injective.eq_iff]

theorem recognition_iff_signs (h : Simple G) :
    Recognizable G ↔ ∃ b, EqualSigns h b := exists_congr (pfaffian_iff_signs h)

end Pfaffian
