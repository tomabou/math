import FastLDMI.Tier.Small.Point

/-! # Embedding a scope and bounding a sparse row -/

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Tier.Small
open Arbor Traverse Stream Polar Polar.Frontier Pulse MM MM.Schur Material
open Emit (ordinal ordinal_len)
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {a b p q m n k H : ℕ} {x y : Traverse.State V K} {t : Policy}
  {r : Axis V} {s s' : Traverse.Entry V K} {e : V ≃ Fin m}
  {es : List (Traverse.Entry V K)} {F : Jobs V K k}
  {α β : Fin k} {i j h : Fin m} {u w : Fin n}
  {A B : Sq K (m+n)} {G L : Square K m k}
  {D : Finset (Fin m)} {Z : Finset V}


def members (n : ℕ) (e : V ≃ Fin m) (s : Traverse.Entry V K) :=
  Rectangular.indices (ordinal (m+n)) (Stream.bitAt e s)

omit [Fintype V] [Field K]

theorem members_time (n : ℕ) (e : V ≃ Fin m) (s : Traverse.Entry V K) :
    (members n e s).time ≤ 8+(m+n)*63 := by
  simpa only [ordinal_len] using Rectangular.indices_time (ordinal (m+n)) (bitAt_time e s)

theorem members_nodup (n : ℕ) (e : V ≃ Fin m) (s : Traverse.Entry V K) :
    (members n e s).val.Nodup :=
  Rectangular.indices_nodup .. 

theorem mem (n : ℕ) (e : V ≃ Fin m) (s : Traverse.Entry V K) (j : Fin (m+n)) :
    j ∈ (members n e s).val ↔ ∃ x ∈ s.item.scope, Fin.castAdd n (e x) = j := by
  rw [members,Rectangular.indices_mem,bitAt_val,area]
  split
  next h =>
    rw [decide_eq_true_eq]
    constructor
    · intro u
      exact ⟨_,u,by rw [e.apply_symm_apply]; rfl⟩
    rintro ⟨x,u,rfl⟩
    exact (e.symm_apply_apply x).symm ▸ u
  next h =>
    apply iff_of_false (by decide)
    rintro ⟨x,_,rfl⟩
    exact h (e x).isLt

theorem mem_phys (n : ℕ) (e : V ≃ Fin m) (s : Traverse.Entry V K) (i : Fin m) :
    Fin.castAdd n i ∈ (members n e s).val ↔ e.symm i ∈ s.item.scope := by
  rw [members,Rectangular.indices_mem,bitAt_val,area,dif_pos (show (Fin.castAdd n i).val < m from i.isLt),decide_eq_true_eq]
  rfl

theorem mem_aux (e : V ≃ Fin m) (s : Traverse.Entry V K) (u : Fin n) :
    Fin.natAdd m u ∉ (members n e s).val := by
  rw [members,Rectangular.indices_mem,bitAt_val,area,dif_neg]
  · decide
  simp

theorem members_length (n : ℕ) (e : V ≃ Fin m) (s : Traverse.Entry V K) :
    (members n e s).val.length = s.item.scope.card := by
  have p : (members n e s).val.toFinset =
      s.item.scope.image (fun x => Fin.castAdd n (e x)) := by
    ext; rw [List.mem_toFinset,mem,mem_image]
  rw [← List.toFinset_card_of_nodup (members_nodup ..),p]
  apply card_image_of_injective
  intro i j h
  exact e.injective (Fin.ext (congrArg (@Fin.val (m+n)) h))

end
end FastLDMI.Tier.Small
