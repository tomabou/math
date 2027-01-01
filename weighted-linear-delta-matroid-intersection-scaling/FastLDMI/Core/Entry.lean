import FastLDMI.Core.Origin

/-!
# Initialization at each signed digit

The numerical lower bound follows from local inequalities on nonzero
matrix entries. A cut contains both copies of every pair it meets.
Only the projection to terminals contributes to parity on an exchange.
-/
open Finset LDMI Sum
open scoped symmDiff
namespace FastLDMI
namespace CutList

variable {V K : Type} [DecidableEq V] {s : Finset V} {m : V → V}

theorem bound_match (L : CutList V) (p : V → ℤ) (h : Paired m s)
    (ok : ∀ x ∈ s, dist L x (m x) ≤ p x + p (m x)) :
    tax L s ≤ ∑ x ∈ s, p x := by
  refine h.induction (p := fun t => (∀ x ∈ t, dist L x (m x) ≤ p x + p (m x)) →
      tax L t ≤ ∑ x ∈ t, p x) (by simp) ?_ ok
  intro x t hx hy hn _ _ ih sub
  have a := sub x (by simp)
  have b := ih (fun z hz => sub z (by simp [hz]))
  have d : Disjoint ({x,m x} : Finset V) t := by grind
  have c := tax_subadd L {x,m x} t
  rw [xor_union d,tax_pair L hn.symm,show ({x,m x} : Finset V) ∪ t =
    insert x (insert (m x) t) by ext; grind] at c
  rw [sum_insert (by grind),sum_insert hy]
  omega

theorem bound_reg [Fintype V] [Field K] {A : Mat V K} (L : CutList V)
    (p : V → ℤ) (alt : Alt A) (h : Reg A s)
    (ok : ∀ x y, Edge A x y → dist L x y ≤ p x + p y) :
    tax L s ≤ ∑ x ∈ s, p x := by
  obtain ⟨m,r⟩ := h.matching alt
  exact bound_match L p r.toPaired (fun x hx => ok x (m x) (r.edge hx))

end CutList

variable {T I K : Type} [DecidableEq T] [DecidableEq I]
  {A : Mat (Axes T I) K} {t : Finset T} {d : Finset I}

def restrictCuts (L : CutList (Axes T I)) : CutList T := L.map fun e => (e.1.toLeft,e.2)

def Unsplit (L : CutList (Axes T I)) :=
  ∀ e ∈ L, ∀ i : I, inr (inl i) ∈ e.1 ↔ inr (inr i) ∈ e.1

theorem tax_restrict {L : CutList (Axes T I)} (h : Unsplit L)
    (v : Finset T) (f : Finset I) :
    CutList.tax (restrictCuts L) v = CutList.tax L (axes v f) := by
  induction L with
  | nil => rfl
  | cons e l ih =>
    rw [Unsplit,List.forall_mem_cons] at h
    let g := e.1.toRight.toLeft
    have eq : axes v f ∩ e.1 = axes (v ∩ e.1.toLeft) (f ∩ g) := by
      ext x
      rcases x with i|(i|i) <;> simp [g,h.1]
    have par : (axes v f ∩ e.1).card % 2 = (v ∩ e.1.toLeft).card % 2 := by
      rw [eq,axes_card]; omega
    rw [show restrictCuts (e::l) = (e.1.toLeft,e.2) :: restrictCuts l from rfl,
      CutList.tax_cons,CutList.tax_cons,par,ih h.2]

def pairSum (p : Axes T I → ℤ) (i : I) := p (inr (inl i)) + p (inr (inr i))
def terminalSum (p : Axes T I → ℤ) (x : T) := -p (inl x)

omit [DecidableEq T] [DecidableEq I] in
theorem sum_axes (p : Axes T I → ℤ) (v : Finset T) (f : Finset I) :
    (∑ i ∈ axes v f, p i) =
      (∑ i ∈ f, pairSum p i) - (∑ i ∈ v, terminalSum p i) := by
  simp only [axes,sum_disjSum,pairSum,terminalSum,sum_neg_distrib,sum_add_distrib]
  omega


variable [Fintype T] [Fintype I] [Field K]

theorem chart_entry (p : Axes T I → ℤ) (alt : Alt A)
    {L : CutList (Axes T I)} (cuts : Unsplit L)
    (safe : ∀ x y, Edge A x y → CutList.dist L x y ≤ p x + p y) :
    (Chart.mk A univ (pairSum p) (terminalSum p)).lower (restrictCuts L) := by
  rintro v f ⟨_,r⟩
  rw [tax_restrict cuts]
  have e := CutList.bound_reg L p alt r safe
  rw [sum_axes] at e
  exact e

namespace First

open Scaling
def isolated (A : Mat (Axes T I) K) := ∀ i j, A (inr i) (inr j) = 0

def physical (b : I → ℤ) (l : ℤ) : Axes T I → ℤ
  | inl _ => 2 * (1 + l)
  | inr (inl i) | inr (inr i) => 2 * (b i - l)

def chart (A : Mat (Axes T I) K) (b : I → ℤ) (l : ℤ) : Chart T I K :=
  ⟨A,univ,marked b (fun _ => l),fun _ => -(2 * (1 + l))⟩

variable {b : I → ℤ} {l : ℤ}

omit [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I] in
theorem safe (z : isolated A) (signs : ∀ i, b i = -1 ∨ b i = 0) (hl : 0 ≤ l)
    (x y : Axes T I) (e : Edge A x y) :
    0 ≤ physical b l x + physical b l y := by
  match x,y with
  | inl _, inl _ => simp only [physical]; omega
  | inr u,inr v => exact False.elim (e (z u v))
  | inl _,inr (inl i) | inl _,inr (inr i) | inr (inl i),inl _ | inr (inr i),inl _ =>
    have := signs i
    simp only [physical]; omega

theorem lower (alt : Alt A) (z : isolated A) (signs : ∀ i, b i = -1 ∨ b i = 0) (hl : 0 ≤ l) :
    (chart A b l).lower [] := by
  have eq : pairSum (T := T) (physical b l) = marked b (fun _ => l) := by
    funext i
    simp only [pairSum,physical,marked,price]
    omega
  have h := chart_entry (physical b l) alt (L := []) (by simp [Unsplit]) (safe z signs hl)
  rw [eq] at h
  exact h

omit [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I] [Field K] in
theorem cost_nonpos (signs : ∀ i, b i = -1 ∨ b i = 0) (hl : 0 ≤ l) (o : Finset I) :
    total (marked b (fun _ => l)) o ≤ 0 := by
  apply sum_nonpos
  intro i _
  have := signs i
  simp only [marked,price]
  omega

theorem entry_gap (alt : Alt A) (z : isolated A) (signs : ∀ i, b i = -1 ∨ b i = 0)
    (hl : 0 ≤ l) {o : Finset I} (ok : Complete A o) :
    let S := chart A b l
    let diff := total S.fee o - ∑ x ∈ S.live, S.price x
    0 ≤ diff ∧ diff ≤ (Fintype.card T : ℤ) * (2 * (1 + l)) := by
  have hh := (lower alt z signs hl).nonneg univ o ⟨Subset.rfl,ok⟩
  refine ⟨hh,?_⟩
  have c := cost_nonpos signs hl o
  dsimp only [chart]
  rw [sum_const,card_univ,nsmul_eq_mul,mul_neg]
  omega

end First
end FastLDMI
