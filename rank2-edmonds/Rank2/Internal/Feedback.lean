import Rank2.Internal.Shift
import Rank2.Forest.Mask

/-! Endpoint feedback preserves the vanishing of every restriction.
The resolvents at the two ends of the comparison are both regular
over the same function field. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Cut
open Pencil Transfer
open Forest (mask mask_mul mul_mask)
variable {K : Type} [Field K] {m : ℕ} {D C X S T : Mid m K}
    {a f : Left m K} {b g : Right m K} {s : Support m} {t : Fin m → K}

theorem compare (h : Resolves C X S) (k : Resolves D X T) :
    T = S + S * (D-C) * T := by
  have ht : X*D*T = T-X := eq_sub_of_add_eq' k.left
  have hs : S*C*X = S-X := eq_sub_of_add_eq' h.right
  have hh := congrArg (fun M => S*C*M) k.left
  rw [Matrix.mul_add,← Matrix.mul_assoc (S*C) (X*D),← Matrix.mul_assoc (S*C) X D,hs,Matrix.sub_mul,Matrix.sub_mul,ht] at hh
  rw [Matrix.mul_sub,Matrix.sub_mul,← hh]
  abel

theorem compare' (h : Resolves C X S) (k : Resolves D X T) :
    T = S + T * (D-C) * S := by
  have hh := compare k h
  rw [← neg_sub,Matrix.mul_neg,Matrix.neg_mul] at hh
  rw [← sub_eq_add_neg] at hh
  exact (sub_eq_iff_eq_add.mp hh.symm)

theorem incoming (h : Vanishes a C b s t) (f : Left m K) :
    Vanishes a (C+b*f) b s t := by
  let hr := of_regular (displacement_regular C s t)
  let hu := of_regular (displacement_regular (C+b*f) s t)
  have he := compare hr hu
  rw [Matrix.map_add _ (map_add _),Matrix.map_mul,add_sub_cancel_left] at he
  unfold Vanishes at *
  rw [Matrix.map_add _ (map_add _),Matrix.map_mul,he,Matrix.mul_add,Matrix.add_mul,h,zero_add]
  simp only [← Matrix.mul_assoc,h,Matrix.zero_mul]

theorem outgoing (h : Vanishes a C b s t) (g : Right m K) :
    Vanishes a (C+g*a) b s t := by
  let hr := of_regular (displacement_regular C s t)
  let hu := of_regular (displacement_regular (C+g*a) s t)
  have he := compare' hr hu
  rw [Matrix.map_add _ (map_add _),Matrix.map_mul,add_sub_cancel_left] at he
  unfold Vanishes at *
  rw [Matrix.map_add _ (map_add _),Matrix.map_mul,he,Matrix.mul_add,Matrix.add_mul,h,zero_add]
  simp only [Matrix.mul_assoc] at h ⊢
  rw [h,Matrix.mul_zero,Matrix.mul_zero,Matrix.mul_zero]

def closed (a : Left m K) (C : Mid m K) (b : Right m K) (f : Left m K) (g : Right m K) :=
  C - b*f - g*a

theorem feedback (f : Left m K) (g : Right m K) :
    Vanishes a (closed a C b f g) b s t ↔ Vanishes a C b s t := by
  constructor
  · intro h
    simpa only [closed,sub_add_cancel] using incoming (outgoing h g) f
  · intro h
    simpa only [closed,Matrix.mul_neg,Matrix.neg_mul,sub_eq_add_neg] using
      outgoing (incoming h (-f)) (-g)

theorem scales_mask (s : Support m) {x : Fin m → K} (h : Supported s x) :
    mask s K * scales x = scales x := by
  ext i j
  rw [mask_mul]
  cases hi : s i.1
  · by_cases e : i = j
    · subst j; simp [scales,h _ hi]
    · simp [scales,e]
  · rfl

theorem mask_scales (s : Support m) {x : Fin m → K} (h : Supported s x) :
    scales x * mask s K = scales x := by
  ext i j
  rw [mul_mask]
  by_cases e : i = j
  · subst j
    cases hi : s i.1
    · simp [scales,h _ hi]
    · simp
  · simp [scales,e]

theorem mask_solve {x : Fin m → K} (hr : Resolves C (scales x) S) (hx : Supported s x) :
    mask s K * S = S := by
  have hh := congrArg (fun M => mask s K * M) hr.left
  rw [Matrix.mul_add,← Matrix.mul_assoc,← Matrix.mul_assoc,scales_mask s hx,hr.left] at hh
  exact hh.symm

theorem solve_mask {x : Fin m → K} (hr : Resolves C (scales x) S) (hx : Supported s x) :
    S * mask s K = S := by
  have hh := congrArg (fun M => M * mask s K) hr.right
  rw [Matrix.add_mul,Matrix.mul_assoc,mask_scales s hx,hr.right] at hh
  exact hh.symm

end Rank2.Internal.Cut

