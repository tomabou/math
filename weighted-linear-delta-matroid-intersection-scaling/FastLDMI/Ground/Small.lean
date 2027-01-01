import FastLDMI.Replay.Run

/-! # Block size at the end of the downward pass -/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Ground
open Polar Arbor Unroll Replay
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Input V K} {D : Finset V} {x : Stripe V K}
  {m p : V → V} {L M : Matrix V V K} {i j : V}

structure Small (p m : V → V) : Prop where
  back : ∀ i, p (p i) = i
  part : ∀ i j, m j = m i ↔ j = i ∨ j = p i

omit [Fintype V] in
theorem small (u : Valid P D x L) (b : Bottom x) : Small P.mate x.m := by
  suffices ∀ i, P.mate (P.mate i) = i ∧
      ∀ j, x.m j = x.m i ↔ j = i ∨ j = P.mate i from
    ⟨fun i => (this i).1,fun i => (this i).2⟩
  intro i
  have h := u.real i
  generalize e : x.nodes (x.m i) = t at h
  cases h with
  | fork => exact (b i _ _ _ _ e).elim
  | point v =>
    have a := (v.singleton i).mp rfl
    have f : P.mate i = i := by rw [a,v.fixed]
    rw [f,f]
    exact ⟨rfl,fun j => by simpa [group,← a] using v.singleton j⟩
  | pair v =>
    rcases (v.two i).mp rfl with a|a
    · exact ⟨by rw [a,v.returnTo],fun j => by
        rw [a,u.fixed]; exact v.two j⟩
    refine ⟨by rw [a,v.returnTo],fun j => ?_⟩
    have t : P.mate i = x.m i := (congrArg _ a).trans v.returnTo
    rw [t,or_comm]
    exact (v.two j).trans (or_congr Iff.rfl (by rw [← a]))

namespace Small
variable (w : Small p m)
include w

omit [Fintype V] [DecidableEq V] in
theorem inside (i : V) : m (p i) = m i := (w.part ..).mpr (.inr rfl)

omit [Fintype V] [DecidableEq V] in
theorem span (h : p i ≠ i) :
    Span (fun j => m j = m i) (fun a : Fin 2 => if a = 0 then i else p i) := by
  constructor
  · intro a b
    fin_cases a <;> fin_cases b <;> simp [h,h.symm]
  · intro a; split
    · rfl
    exact w.inside i
  intro j v
  rcases (w.part i j).mp v with rfl|rfl
  · exact ⟨0,if_pos rfl⟩
  exact ⟨1,if_neg (by decide)⟩

omit [Fintype V] [DecidableEq V] in
theorem outside (l : LocalTo m L) (a : j ≠ i) (b : j ≠ p i) : L i j = 0 :=
  l.zero fun e => ((w.part i j).mp e.symm).elim a b

theorem row {J : Type} (l : LocalTo m L) (B : Matrix V J K) (i : V) (j : J) :
    (L * B) i j = L i i * B i j + if p i = i then 0 else L i (p i) * B (p i) j := by
  rw [Matrix.mul_apply]
  by_cases v : p i = i
  · rw [if_pos v,add_zero]
    exact sum_eq_single_of_mem i (mem_univ _) fun a _ h => by
      rw [w.outside l h (v.symm ▸ h),zero_mul]
  rw [if_neg v,← sum_pair (Ne.symm v) (f:=fun a => L i a * B a j)]
  refine (sum_subset (subset_univ _) ?_).symm
  intro a _ h
  simp only [mem_insert,mem_singleton,not_or] at h
  rw [w.outside l h.1 h.2,zero_mul]

end Small
end
end FastLDMI.Ground
