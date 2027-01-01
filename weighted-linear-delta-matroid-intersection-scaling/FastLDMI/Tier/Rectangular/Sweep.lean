import FastLDMI.Tier.Rectangular.Support

/-! # Metered full and partial applications of one sparse fan -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Tier.Rectangular
open Polar Polar.Frontier Pulse
noncomputable section
variable {I K : Type} [DecidableEq I] [Field K]
    {A B : Matrix I I K} {s t : List I} {r z : I → K}
    {h i j x y : I} {d : K} {a : Axis I} {m n : ℕ}


variable [DecidableEq K]

def update (a : Axis I) (A : Matrix I I K) (h : I) (r : I → K) (t : List I) := do
  let s ← indices a (nonzero r)
  apply a A h r s t

def total (a : Axis I) (A : Matrix I I K) (h : I) (r : I → K) := do
  let t ← ref a.indices
  update a A h r t

def partialAt (a : Axis I) (A : Matrix I I K) (h : I) (r : I → K)
    (f : I → Pulse Bool) := do
  let t ← indices a f
  update a A h r t

theorem update_alt (a : Axis I) (b : Alt A) (h : I) (r : I → K) (u : t.Nodup) :
    Alt (update a A h r t).val :=
  apply_alt a b h r (indices_nodup ..) u

variable [Fintype I]

theorem total_eq (a : Axis I) (b : Alt A) (h : I) (r : I → K) :
    (total a A h r).val = (fork h r)ᵀ * A * fork h r :=
  exactAll a b h (indices_nodup ..) (support a r)

theorem partial_eq (a : Axis I) {c : I → I → Prop} {f : I → Pulse Bool}
    (b : Alt B) (w : Symmetric c) (q : ∀ i j, c i j → r i ≠ 0 → c h j ∧ (f j).val)
    (p : Matches c A B) :
    Matches c (partialAt a A h r f).val ((fork h r)ᵀ * B * fork h r) :=
  exactOn a (indices_nodup ..) (indices_nodup ..) b w (support a r)
    (fun i j x y => ⟨(q i j x y).1,(indices_mem ..).mpr (q i j x y).2⟩) p

theorem update_time (a : Axis I) (A : Matrix I I K) (h : I) (r : I → K) (t : List I) :
    (update a A h r t).time ≤ 17+a.len*52+weight r*(14+t.length*73) := by
  have b := indices_time a (nonzero_time r)
  have p := apply_time a A h r (indices a (nonzero r)).val t
  rw [support_length] at p
  rw [update,bind_time]; omega

theorem total_time (a : Axis I) (A : Matrix I I K) (h : I) (r : I → K) :
    (total a A h r).time ≤ 80*(a.len+1)*(weight r+1) := by
  have t := update_time a A h r a.indices
  change (update a A h r a.indices).time ≤ 17+a.len*52+weight r*(14+a.len*73) at t
  rw [total,bind_time,ref_time,ref_val]
  nlinarith

theorem partial_time (a : Axis I) (A : Matrix I I K) (h : I) (r : I → K)
    {f : I → Pulse Bool} (v : ∀ i, (f i).time ≤ n) :
    (partialAt a A h r f).time ≤ 26+a.len*(n+83)+weight r*(14+
      (univ.filter fun i => (f i).val).card*73) := by
  have b := indices_time a v
  have p := update_time a A h r (indices a f).val
  rw [indices_card] at p
  rw [partialAt,bind_time]
  rw [show n+83 = n+31+52 by omega,Nat.mul_add a.len (n+31)]
  omega

end
end FastLDMI.Tier.Rectangular
