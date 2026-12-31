import NR53.Augment
import Mathlib.Data.Finset.SymmDiff

/-! F.4. The list in a path is in reverse execution order.
Only the initial basis carries a shortest-length lower bound. -/
set_option autoImplicit false
namespace NR53
open Finset
open scoped symmDiff
variable {F : Type} [Field F] {r p : ℕ}

def hits (q : List (Selection p)) (i : Fin p) : ℕ :=
  q.countP (fun s => decide (i ∈ s))

def lengths (q : List (Selection p)) : ℕ := (q.map Finset.card).sum

def repeats (q : List (Selection p)) : ℕ := ∑ i, hits q i / 2

def ind (s : Selection p) (i : Fin p) : ℕ := if i ∈ s then 1 else 0

theorem hits_more (q : List (Selection p)) (s : Selection p) (i : Fin p) :
    hits (s :: q) i = hits q i + ind s i := by
  simp [hits,List.countP_cons,ind]

theorem ind_card (s : Selection p) : ∑ i, ind s i = s.card := by
  simp [ind]

theorem hits_sum (q : List (Selection p)) : ∑ i, hits q i = lengths q := by
  induction q with
  | nil => simp [hits,lengths]
  | cons s q ih =>
    simp only [hits_more,sum_add_distrib,ih,ind_card]
    simp [lengths,Nat.add_comm]

theorem card_diff (s t : Selection p) : (s ∆ t).card = distance s t := by
  rw [Finset.symmDiff_def,card_union_of_disjoint]
  · rfl
  · exact disjoint_left.mpr (fun _ h g => (mem_sdiff.mp h).2 (mem_sdiff.mp g).1)

theorem ind_xor (s t u : Selection p) (i : Fin p) :
    (ind (s ∆ t) i + ind (t ∆ u) i) % 2 = ind (s ∆ u) i := by
  by_cases a : i ∈ s <;> by_cases b : i ∈ t <;> by_cases c : i ∈ u <;>
    simp [ind,Finset.mem_symmDiff,a,b,c]

theorem triangle_exact (s t u : Selection p) :
    distance s t + distance t u = distance s u + 2*((s ∆ t) ∩ (t ∆ u)).card := by
  rw [← card_diff,← card_diff,← card_diff,← ind_card,← ind_card,← ind_card,← ind_card]
  rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases a : i ∈ s <;> by_cases b : i ∈ t <;> by_cases c : i ∈ u <;>
    simp [ind,Finset.mem_symmDiff,a,b,c]

inductive Path (A : Mat F r p) (J : Selection p) (S : Selection r) :
    Selection p → Selection r → List (Selection p) → Prop where
  | start (x : Completed A J S) : Path A J S J S []
  | step {K T L U q} (old : Path A J S K T q) (next : Augment A K T L U) :
      Path A J S L U ((K ∆ L) :: q)

namespace Path
variable {A : Mat F r p} {J K L : Selection p} {S T U : Selection r}
  {q : List (Selection p)} {d : ℕ}

theorem ends (h : Path A J S K T q) :
    Completed A J S ∧ Completed A K T ∧ K.card = J.card + q.length ∧
      T ⊆ S ∧ T.card + 2*q.length = S.card := by
  induction h with
  | start x => exact ⟨x,x,by simp,subset_rfl,by simp⟩
  | step old next ih =>
    obtain ⟨x,y,k,s,t⟩ := ih
    have := next.gain y
    have := next.1.2
    have := x.2
    exact ⟨x,next.1,by rw [List.length_cons]; omega,Subset.trans next.2.1 s,
      by rw [List.length_cons]; omega⟩

theorem odd_hits (h : Path A J S K T q) (i : Fin p) :
    hits q i % 2 = ind (J ∆ K) i := by
  induction h with
  | start => simp [ind,hits]
  | @step K T L U q old next ih =>
    rw [hits_more,← ind_xor J K L,← ih]
    omega

theorem exact_length (h : Path A J S K T q) :
    distance J K + 2 * repeats q = lengths q := by
  rw [← card_diff,← ind_card,repeats,mul_sum,← sum_add_distrib,← hits_sum]
  apply sum_congr rfl
  intro i _
  rw [← h.odd_hits]
  omega

theorem lower (h : Path A J S K T q) (lo : Lower A J S d) :
    q.length*d ≤ distance J K := by
  have ⟨x,y,hk,_⟩ := h.ends
  have e := endpoint_lower x y.free lo
  rwa [hk,Nat.add_sub_cancel_left] at e

theorem same_length (h : Path A J S K T q) (lo : Lower A J S d)
    (same : ∀ s ∈ q, s.card = d) :
    distance J K = q.length*d ∧ ∀ i, hits q i ≤ 1 := by
  have ht : lengths q = q.length*d := by
    clear h
    induction q with
    | nil => simp [lengths]
    | cons s q ih =>
      have e := ih (fun x hx => same x (List.mem_cons_of_mem _ hx))
      change s.card + lengths q = (q.length+1)*d
      rw [e,same s (List.mem_cons_self ..),Nat.add_mul,Nat.one_mul,Nat.add_comm]
  have := h.exact_length
  have := h.lower lo
  refine ⟨by omega, fun i => ?_⟩
  have le : hits q i / 2 ≤ repeats q :=
    single_le_sum (f := fun j => hits q j / 2) (fun _ _ => Nat.zero_le _) (mem_univ i)
  omega

theorem reuse (h : Path A J S K T q) (lo : Lower A J S d)
    (same : ∀ s ∈ q, s.card = d) (next : Augment A K T L U) :
    d + 2*((J ∆ K) ∩ (K ∆ L)).card ≤ distance K L := by
  have hx := (h.same_length lo same).1
  have hy := (Path.step h next).lower lo
  rw [List.length_cons,Nat.add_mul,Nat.one_mul] at hy
  have := triangle_exact J K L
  omega

theorem monotone_after_shortest (x : Completed A J S) (lo : Lower A J S d)
    (next : Augment A J S K T) (short : distance J K = d) : Lower A K T d := by
  intro L U h
  have e := (Path.step (Path.start x) next).reuse lo
    (by simp [card_diff,short]) h
  omega

end Path
end NR53
