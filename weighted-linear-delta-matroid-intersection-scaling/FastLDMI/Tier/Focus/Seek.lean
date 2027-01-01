import FastLDMI.Tier.Focus.Mask

/-! # Priority search, including the negative answer -/

open Matrix Finset LDMI
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Focus
open Polar Arbor Unroll Inventory Pulse Traverse
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {P P₀ : Book V K} {M N A : Polar.Change V K} {Y Z : Bin V K}
  {i j h : V} {l : ℤ} {f : V → K} {B : Bed V K} {c : V → Twig V K}
  {a b p q : ℕ}
  {x y : State V K} {t : Policy} {z : Traverse.View V K}
  {r : Axis V} {D : Disk V K} {v : Batch.Frame V K} {s : Traverse.Entry V K}
  {u : Store V K} {es : List (Traverse.Entry V K)}


variable [DecidableEq K]

def seek (r : Axis V) (t : Policy) (x : State V K) := do
  let y ← mask r t x
  let s ← find r t y
  Pulse.cases s (fun _ => find r t x) (fun _ => ref s)

omit [Fintype V] in
theorem seek_time (r : Axis V) (t : Policy) (x : State V K) :
    (seek r t x).time ≤ 96+r.len*380 := by
  have a := mask_time r t x
  have b := find_time r t (mask r t x).val
  have c := find_time r t x
  rw [seek,bind_time,bind_time,cases_time]
  split
  · omega
  simp only [ref_time]
  omega

theorem seek_spec (r : Axis V) (t : Policy) (x : State V K)
    (u : ∀ i, x.m (x.m i) = x.m i) :
    match (seek r t x).val with
    | none => Stop t x
    | some v => Passed t x v ∧ (Wide t x v.1 ∨ barred t x) := by
  simp only [seek,bind_val,cases_val,mask_val]
  have p := find_spec r t (visible t x) u
  cases m : (find r t (visible t x)).val with
  | some v =>
    rw [m] at p
    have w := (masked t x _ _ _ _ _).mp p
    exact ⟨w.1,.inl w.2⟩
  | none =>
    rw [m] at p
    have w : barred t x := fun _ _ _ _ _ e d =>
      p _ _ _ _ _ ((masked ..).mpr ⟨e,d⟩)
    have h := find_spec r t x u
    cases q : (find r t x).val with
    | none => rw [q] at h; exact h
    | some v => rw [q] at h; exact ⟨h,.inr w⟩


end
end FastLDMI.Tier.Focus
