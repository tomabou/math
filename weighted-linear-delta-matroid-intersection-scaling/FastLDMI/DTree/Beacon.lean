import FastLDMI.DTree.Labels

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

open Tier Arbor Tier.Traverse Tier.Stream Polar.Frontier
variable {W : Type} [Fintype W] [DecidableEq W]
    {ρ : W → V} {o h : W} {x y : Traverse.State V K} {s : Traverse.Entry V K}
    {k t m : ℕ} {σ : V ≃ Fin m} {J : Jobs V K k} {policy : Policy}
    {z : Route.Locus policy J}

open MM Arms.Dag

/-! # One earliest changed event per ambient position -/

def Changed (s : Traverse.Entry V K) (i : V) := i = s.item.hub ∧ s.frame.isSome = true

def firstMark (J : Jobs V K k) (i : V) : (t : ℕ) → t ≤ k → Result ℕ
  | 0,_ => ⟨k,steps [.read,.jump,.read,.write]⟩
  | t+1,d =>
    let r := firstMark J i t (Nat.le_of_succ_le d)
    let s := J ⟨t,d⟩
    ⟨min r.value (if i = s.item.hub ∧ s.frame.isSome then t else k),
      r.cost + steps [.read,.jump,.read,.read,.read,.jump,.read,.read,.read,.read,.read,
        .read,.read,.jump,.read,.read,.jump,.jump,.read,.read,.jump,.read,.read,.jump,
        .read,.write]⟩

omit [Fintype V] [Field K] in
theorem firstMark_cost (J : Jobs V K k) (i : V) (d : t ≤ k) :
    (firstMark J i t d).cost ≤ 4+26*t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    rw [firstMark]
    change (firstMark J i t _).cost+26 ≤ _
    have := ih (Nat.le_of_succ_le d); omega

omit [Fintype V] [Field K] in
theorem firstMark_ok (J : Jobs V K k) (i : V) (d : t ≤ k) :
    let x := firstMark J i t d
    (x.value < t ∨ x.value = k) ∧
    ∀ u ≤ t, x.value < u ↔ history volume J u i ≠ 0 := by
  induction t with
  | zero => simp [firstMark,history]
  | succ t ih =>
    obtain ⟨b,e⟩ := ih (Nat.le_of_succ_le d)
    let a := (firstMark J i t (Nat.le_of_succ_le d)).value
    let s := J ⟨t,d⟩
    change a < t ∨ a = k at b
    change ∀ u ≤ t, a < u ↔ _ at e
    rw [firstMark]
    let m := if i = s.item.hub ∧ s.frame.isSome then t else k
    change (min a m < t+1 ∨ min a m = k) ∧ ∀ u ≤ t+1, min a m < u ↔ _
    have v : m = t ∨ m = k := by unfold m; split <;> simp
    refine ⟨by omega,?_⟩
    intro u r
    rcases Nat.eq_or_lt_of_le r with r|r
    · subst u
      have f := e t le_rfl
      rw [history,dif_pos (show t < k from d)]
      change min a m < t+1 ↔ history volume J t i + (if i = s.item.hub then volume s else 0) ≠ 0
      unfold m volume at *
      cases q : s.frame <;> by_cases n : i = s.item.hub <;>
        simp only [q,n,if_true,if_false,and_self,false_and,true_and,Option.isSome_none,
          Option.isSome_some,Bool.false_eq_true] at * <;> omega
    rw [← e u (by omega)]; omega

def marks (v : Index V) (J : Jobs V K k) := v.fill k fun i => firstMark J i k le_rfl

def Flags (J : Jobs V K k) (a : V → ℕ) :=
  ∀ i t, t ≤ k → (a i < t ↔ history volume J t i ≠ 0)

omit [Field K] in
theorem marks_ok (v : Index V) (J : Jobs V K k) :
    Flags J (marks v J).value ∧
    (marks v J).cost ≤ 8+(11+26*k)*Fintype.card V := by
  obtain ⟨a,b⟩ := v.fill_spec k (fun i => firstMark J i k le_rfl) _ (fun _ => rfl)
    (fun i => firstMark_cost J i le_rfl)
  rw [v.length] at b
  rw [marks,a]
  exact ⟨fun i => (firstMark_ok J i le_rfl).2,by simpa only [← add_assoc] using b⟩

variable {φ : V → ℕ}

def testMark (φ : V → ℕ) (ρ : W → V) (t : ℕ) (v : Index W) :=
  Index.any (fun i => ⟨decide (φ (ρ i) < t),steps
    [.read,.read,.read,.read,.read,.read,.jump,.write]⟩) v.list

omit [Fintype V] [Field K] [DecidableEq W] in
theorem testMark_spec (v : Index W) (ρ : W → V) (q : Flags J φ) (d : t ≤ k) :
    ((testMark φ ρ t v).value ↔ portion volume J t ρ ≠ 0) ∧
    (testMark φ ρ t v).cost ≤ 3+20*v.len := by
  have h := Index.any_spec (p:=fun i => φ (ρ i) < t) (n:=8)
    (fun i => ⟨decide (φ (ρ i) < t),8⟩) v.list (fun _ => decide_eq_true_iff) (fun _ => le_rfl)
  refine ⟨h.1.trans ?_,h.2⟩
  simp only [v.contains,true_and,fun i => q i t d,portion,
    sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _),mem_univ,forall_const,ne_eq,not_forall]

end
end FastLDMI.DTree
