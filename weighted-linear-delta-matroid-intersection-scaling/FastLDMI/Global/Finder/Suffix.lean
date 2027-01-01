import FastLDMI.Brook.Record

/-! # Allowance for a removed prefix of a chronological path -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Global.Finder
open Polar Arbor
noncomputable section

namespace Path
open Stability FastLDMI.Motion Isle
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {P Q : Arbor.Input V K} {h i j k : V} {L M N : Matrix V V K}
    {C D E : Finset V} {q : V → ℤ} {f : V → K} {x y z : Store V K}
    {d : FastLDMI.Motion.Decision V K} {a : V → Twig V K} {b : Bed V K} {u l p : ℤ}
    {τ : Twig V K} {n r A : ℕ}

variable {α : Type} {v w xs ys zs : List α} {s t : ℤ}

def Loss (s : ℤ) (xs ys : List α) := 0 ≤ s ∧ xs.drop s.toNat <:+ ys

namespace Loss

theorem refl (xs : List α) : Loss 0 xs xs := ⟨le_rfl,by simp⟩

theorem whole (s : ℤ) (ys : List α) (p : 0 ≤ s) : Loss s [] ys := ⟨p,by simp⟩

theorem mono (h : Loss s xs ys) (p : s ≤ t) : Loss t xs ys := by
  refine ⟨h.1.trans p,?_⟩
  have d : s.toNat ≤ t.toNat := by omega
  calc
    xs.drop t.toNat = (xs.drop s.toNat).drop (t.toNat-s.toNat) := by
      rw [List.drop_drop,Nat.add_sub_of_le d]
    _ <:+ xs.drop s.toNat := List.drop_suffix ..
    _ <:+ ys := h.2

theorem of_suffix (p : xs <:+ ys) : Loss 0 xs ys := ⟨le_rfl,by simpa⟩

theorem trans (a : Loss s xs ys) (b : Loss t ys zs) : Loss (s+t) xs zs := by
  refine ⟨add_nonneg a.1 b.1,?_⟩
  rw [Int.toNat_add a.1 b.1,← List.drop_drop]
  refine List.IsSuffix.trans ?_ b.2
  obtain ⟨k,e⟩ := a.2
  subst ys
  by_cases y : t.toNat ≤ k.length
  · rw [List.drop_append_of_le_length y]
    exact (List.drop_suffix ..).trans (List.suffix_append ..)
  rw [List.drop_append]
  suffices (xs.drop s.toNat).drop t.toNat <:+
      (xs.drop s.toNat).drop (t.toNat-k.length) from this.trans (List.suffix_append ..)
  have e := List.drop_suffix (i := k.length) (l := (xs.drop s.toNat).drop (t.toNat-k.length))
  rwa [List.drop_drop,Nat.sub_add_cancel (show k.length ≤ t.toNat by omega)] at e

end Loss

end Path

end
end FastLDMI.Global.Finder
