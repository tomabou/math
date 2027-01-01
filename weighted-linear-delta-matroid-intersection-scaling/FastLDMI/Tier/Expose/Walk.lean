import FastLDMI.Tier.Expose.Leaves

/-! # From the traversal trace to one linear decomposition -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Expose
open Polar Bundle Arbor Motion Port Sectional Traverse
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
  [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
  {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
  {X A B : Matrix V V K} {x y : Traverse.State V K} {c d : V → Prop} {h i j : V}
  {q : V → ℤ} {e : U → V} {C D J : Finset V}
  {m n a b s R : ℕ} {δ l : ℤ} {s₀ : Traverse.Entry V K}
  {v : Axis V} {u : Store V K} {z : Traverse.View V K} {f : V → K}
  {c₀ : V → Twig V K} {u₀ : Bed V K} {es : List (Traverse.Entry V K)}
  {g k τ : V → V} {T : Balance.Agenda V} {ξ : WeakPrice.Base V K}


inductive Path (s : ℕ) (P : Book V K) (y : Traverse.State V K) (M : Polar.Change V K) :
    List (Traverse.Entry V K) → Traverse.State V K → Polar.Change V K → Prop
  | nil {a b} (w : Traverse.Valid (policy s) y a b)
      (c : Cache P y.bank All (blank y) M) : Path s P y M [] y M
  | snoc {es x L a b h l z N} (path : Path s P y M es (descend x h l z) (splice x.m h L N))
      (o : Opens s a b P x L h l z N) :
      Path s P y M (es ++ [write x h l z]) x L

variable {a' b' : ℕ}

theorem extract (w : Walk (policy s) y a' b' es x a b) (d : (s:ℤ) ≤ δ)
    (u : Layer m s δ P Y D J x L) :
    ∃ M, Path s P y M es x L ∧ Layer m s δ P Y D J y M := by
  induction w generalizing L with
  | nil w _ => exact ⟨_,.nil w u.start,u⟩
  | snoc w v _ _ ih =>
    obtain ⟨N,o⟩ := enters u.start v (plain v u.guard d)
    obtain ⟨M,j,k⟩ := ih (u.openAt o)
    exact ⟨M,j.snoc o,k⟩

namespace Path
variable (r : Path s P y M es x L)
include r

theorem ordinary : ∀ e ∈ es, e.frame = none := by
  induction r with
  | nil => simp
  | snoc _ o ih =>
    intro e u
    rcases List.mem_append.mp u with t|t
    · exact ih _ t
    rw [List.mem_singleton] at t
    subst e
    exact o.plain

theorem unchanged (w : Walk (policy s) y a' b' es x a b) :
    a = a' ∧ b = b' := by
  have p := w.paid
  have t (u : List (Traverse.Entry V K)) (q : ∀ e ∈ u, e.frame = none) :
      (u.map fun e => e.charge.1).sum = 0 ∧ (u.map fun e => e.charge.2).sum = 0 := by
    induction u with
    | nil => exact ⟨rfl,rfl⟩
    | cons e xs ih =>
      obtain ⟨l,m⟩ := ih (fun _ t => q _ (List.mem_cons_of_mem e t))
      simp only [List.map_cons,List.sum_cons,l,m,add_zero]
      rw [Entry.charge,q e List.mem_cons_self]
      exact ⟨rfl,rfl⟩
  obtain ⟨l,m⟩ := t _ r.ordinary
  rwa [l,m,add_zero,add_zero] at p

theorem merges : Merges y.m x.m := by
  induction r with
  | nil => exact fun _ _ p => p
  | snoc _ o ih => exact fun _ _ p => o.opened.finer (ih p)

theorem cache : Cache P x.bank All (blank x) L := by
  cases r with
  | nil _ w => exact w
  | snoc _ o => exact o.start

theorem steps : es.length ≤ Fintype.card V := by
  have a : es.length + Unroll.count x.toStripe ≤ Unroll.count y.toStripe := by
    induction r with
    | nil => simp
    | snoc _ o ih =>
      have u := o.opened.progress
      simp only [List.length_append,List.length_singleton];omega
  exact le_trans (Nat.le_add_right ..) (a.trans (Unroll.count_le _))

end Path
end
end FastLDMI.Tier.Expose
