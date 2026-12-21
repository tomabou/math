import WLMI.Distances.Refresh
import WLMI.Random.Runtime

/-! # Compiling batched row reductions -/
noncomputable section
namespace WLMI.Fast
open Model Model.Build Gauss
variable {K : Type} [Field K] [DecidableEq K] {r n a b L : ℕ}

def wide (P : Scheme K (2*r) L) (hr : 0 < r) (hn : r ≤ n) :
    MM.Product K r n r ((1200+2*L)*n*r) := by
  obtain ⟨h₁,h₂⟩ := MM.chunks hr hn
  let c := n/r+1
  apply (MM.padProduct le_rfl h₁ le_rfl
    (MM.batch (P.products r hr (by omega)) c)).limit
  change c * r ≤ 2*n at h₂
  have h₃ : c ≤ 2*n := (Nat.le_mul_of_pos_right c hr).trans h₂
  have hd : n ≤ n*r := Nat.le_mul_of_pos_right n hr
  have he : r*r ≤ n*r := Nat.mul_le_mul_right r hn
  have hf : c*r*r ≤ 2*n*r := Nat.mul_le_mul_right _ h₂
  have hx : c*(L*r*r) ≤ 2*L*n*r := by
    calc
      _ = c*r*(L*r) := by ring
      _ ≤ 2*n*(L*r) := Nat.mul_le_mul_right _ h₂
      _ = _ := by ring
  change 10 + r * (4 + r * 100) + r * (4 + c * r * 100) + _ + _ ≤ _
  ring_nf at *
  omega

def dressCode : Build K (fun z : Side K r n => dress z.1 z.2)
    (1+r*(4+r*100)) := by
  apply limit
  · apply fill
    unfold dress
    apply getD
    · apply mapO <;> scalar
    · apply Build.cond
      · scalar
      · exact atom .kone
      · exact atom .kzero
  · norm_num; ring_nf; omega

variable (E : Rect K r r b) (P : MM.Product K r n r a)

def refreshCode : Build K (fun z : Side K r n => refresh E z.1 z.2)
    (20+r*(4+r*100)+b+a) := by
  apply limit
  · unfold refresh
    apply pair
    · apply Build.seq (q := P) (f := fun z : Side K r n => (E.inv (dress z.1 z.2),z.1))
      apply pair
      · exact dressCode.seq E.code
      · scalar
    · scalar
  · omega

end WLMI.Fast
end

/-! # Square-matrix costs are positive -/
noncomputable section
namespace WLMI.Fast
open Model Model.Build Cert Gauss MM
variable {K : Type} [Field K] [DecidableEq K] {r n a d L : ℕ}

theorem stretch_pos (F : Family a a a (a+a+d)) (k : ℕ) : 0 < stretch F k := by
  have hp : 0 < F.base := Nat.zero_lt_of_lt F.large
  unfold stretch Family.rate
  positivity

end WLMI.Fast
end
