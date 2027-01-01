import FastLDMI.Tier.Small.Members

/-! # All local contact contributions on a small branch -/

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


def insertion (e : V ≃ Fin m) (s : Traverse.Entry V K) (A : Sq K (m+n)) := do
  let b ← members n e s
  Rectangular.edit (subtractAt e s) b b A

omit [Fintype V] in
theorem insertion_time (e : V ≃ Fin m) (s : Traverse.Entry V K) (A : Sq K (m+n)) :
    (insertion e s A).time ≤
      12+(m+n)*63+s.item.scope.card*(10+s.item.scope.card*83) := by
  have a := members_time n e s
  have b := Rectangular.edit_time (subtractAt_time e s)
    (members n e s).val (members n e s).val A
  rw [members_length,show 52+31=83 by decide] at b
  rw [insertion,bind_time]; omega

omit [Fintype V] in
theorem insertion_eq (e : V ≃ Fin m) (s : Traverse.Entry V K) (A : Sq K (m+n)) :
    Pending.decode (insertion e s A).val = Pending.decode A +
      pad (Fin n) (-contact e s) := by
  ext i j
  rw [insertion,bind_val,Pending.decode,submatrix_apply,
    Rectangular.edit_val _ _ (members_nodup ..) (members_nodup ..),add_apply]
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      change (if Fin.castAdd n i ∈ _ ∧ Fin.castAdd n j ∈ _ then
        (subtractAt e s (Fin.castAdd n i) (Fin.castAdd n j) _).val
        else _) = _
      simp only [mem_phys,subtractAt_eq]
      simp [Pending.decode,pad,contact,sub_eq_add_neg]
      split <;> simp
    | inr j =>
      rw [if_neg (fun h => mem_aux e s j h.2)]
      simp [Pending.decode,pad]
  | inr i =>
    rw [if_neg (fun h => mem_aux e s i h.1)]
    cases j <;> simp [Pending.decode,pad]

omit [Field K] in
theorem decode_injective : Function.Injective (Pending.decode (K:=K) (m:=m) (n:=n)) := by
  intro A B h
  have t := congrArg (fun M => Matrix.submatrix M finSumFinEquiv.symm finSumFinEquiv.symm) h
  simpa [Pending.decode,submatrix_submatrix] using t

theorem insertion_val (r : Axis V) (e : V ≃ Fin m) (d : Good s) (A : Sq K (m+n)) :
    (insertion e s A).val = applyList A (drops r n e s) := by
  apply decode_injective
  rw [insertion_eq,drop_exact r d]

end
end FastLDMI.Tier.Small
