import WLMI.Delay.DelayNext
import WLMI.Algebra.MatrixTheorem

/-! # Product shapes for the delayed dictionaries -/
noncomputable section
namespace WLMI.MM
open Model Model.Build
variable {K : Type} [Field K] [DecidableEq K] {a b c d m r n k t s u : ℕ}

def tile (P : Product K m r k t) (b : ℕ) :
    Product K m (b*r) k (1+b*(6+k*(4+r*50)+t+3)+(1+m*(4+b*r*50))) :=
  ((table (f := fun x l => mul x.1 (block x.2 l)) (blockCode.seq P)).seq
      stitchCode).equal (fun x => stitch_mul x.1 x.2)

def strip (hr : 0 < r) (hn : r ≤ n) (hm : m ≤ u) (hk : k ≤ u)
    (hm' : m ≤ 1024*r) (hu : 0 < u)
    (P : Product K m r k (t*r*u)) : Product K m n k ((120000+2*t)*n*u) := by
  obtain ⟨h₁,h₂⟩ := chunks hr hn
  let b := n/r+1
  apply (padProduct le_rfl h₁ le_rfl (tile P b)).limit
  change b*r ≤ 2*n at h₂
  have ha := (Nat.le_mul_of_pos_right b hr).trans h₂
  have hb := Nat.le_mul_of_pos_right n hu
  have hd := Nat.le_mul_of_pos_left u (hr.trans_le hn)
  have he : m*k ≤ 1024*(n*u) := by
    rw [← mul_assoc]; exact Nat.mul_le_mul (hm'.trans (Nat.mul_le_mul_left _ hn)) hk
  have hf : k*(b*r) ≤ u*(2*n) := Nat.mul_le_mul hk h₂
  have hg : m*(b*r) ≤ u*(2*n) := Nat.mul_le_mul hm h₂
  have hi : m*n ≤ u*n := Nat.mul_le_mul_right _ hm
  have hj : b*k ≤ 2*n*u := Nat.mul_le_mul ha hk
  have hl : b*r*(t*u) ≤ 2*n*(t*u) := Nat.mul_le_mul_right _ h₂
  change 10+m*(4+k*100)+k*(4+b*r*100)+(1+b*(6+k*(4+r*50)+t*r*u+3)+
    (1+m*(4+b*r*50)))+m*(4+n*100) ≤ _
  ring_nf at *
  omega

def Family.multiplier (F : Family a b c s) := F.rate*F.base^s

def Family.ofScale (F : Family a b c s) (H : Areas a b c s)
    (hu : 0 < u) (hm : m ≤ u^a) (hn : n ≤ u^b) (hk : k ≤ u^c) :
    Product K m n k (F.multiplier*u^s) := by
  let j := Nat.clog F.base u
  have hb : 1 < F.base := F.large
  have ge : u ≤ F.base^j := Nat.le_pow_clog hb _
  have hh (p : ℕ) : u^p ≤ (F.base^p)^j := by
    rw [pow_right_comm]; exact Nat.pow_le_pow_left ge p
  apply (F.product H j (hm.trans (hh _)) (hn.trans (hh _)) (hk.trans (hh _))).limit
  unfold multiplier
  rw [pow_right_comm, mul_assoc,← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (padded_side hb hu) _)

def scale (r : ℕ) := 2 ^ Nat.clog (2^10) r

theorem scale_pos (r : ℕ) : 0 < scale r := Nat.pow_pos (by decide)
theorem scale_lo (r : ℕ) : r ≤ scale r ^ 10 := by
  unfold scale; rw [pow_right_comm]; exact Nat.le_pow_clog (by decide) _
theorem scale_hi (hr : 0 < r) : scale r ^ 10 ≤ 1024*r := by
  unfold scale; rw [pow_right_comm]; exact padded_side (by decide : 1 < 2^10) hr

theorem scale_mid (hr : 0 < r) : scale r ^ 5 ≤ 32*root r := by
  apply sq_le_of_le_sq
  rw [← pow_mul,mul_pow]
  exact (scale_hi hr).trans (Nat.mul_le_mul_left _ (root_sq r))

structure Shapes where
  P : Family 10 6 6 18
  Q : Family 6 10 6 18
  B : Family 10 10 6 21

open OAI.LinearAlgebra.MatrixExponent in
theorem shapes : Nonempty Shapes := by
  obtain ⟨p,i,hp,hi,⟨P⟩⟩ := seed 10 6 6 18 (by norm_num [Rectangle.U,Rectangle.benchmark])
  obtain ⟨q,j,hq,hj,⟨Q⟩⟩ := seed 6 10 6 18 (by norm_num [Rectangle.U,Rectangle.benchmark])
  obtain ⟨b,h,hb,hh,⟨B⟩⟩ := seed 10 10 6 21 (by norm_num [Rectangle.U,Rectangle.benchmark])
  exact ⟨⟨⟨p,i,hp,hi,P⟩,⟨q,j,hq,hj,Q⟩,⟨b,h,hb,hh,B⟩⟩⟩

end WLMI.MM
end

/-! # Rounding the checkpoint spacing and paying for rectangular products -/
noncomputable section
namespace WLMI.MM
open Model Model.Build
variable {K : Type} [Field K] [DecidableEq K] {m r n k t s u p : ℕ}

def outer (r : ℕ) := scale r ^ 6
def inner (r : ℕ) := scale r ^ 3
theorem outer_pos (r : ℕ) : 0 < outer r := Nat.pow_pos (scale_pos _)
theorem inner_pos (r : ℕ) : 0 < inner r := Nat.pow_pos (scale_pos _)

theorem scale_le (r : ℕ) (h : m ≤ n) : scale r ^ m ≤ scale r ^ n :=
  Nat.pow_le_pow_right (scale_pos r) h

theorem outer_hi (hr : 0 < r) : outer r ≤ 1024*r :=
  (scale_le _ (by decide : 6 ≤ 10)).trans (scale_hi hr)
theorem inner_le (r : ℕ) : inner r ≤ outer r := scale_le _ (by decide)

theorem product_hi (hr : 0 < r) : outer r * inner r ≤ 1024*r := by
  unfold outer inner; rw [← pow_add]
  exact (scale_le _ (by decide : 6+3 ≤ 10)).trans (scale_hi hr)

theorem ceiling (hr : 0 < r) (hn : r ≤ n) (t p : ℕ) :
    t * scale r ^ (10+p) ≤ (1024*t) * n * scale r ^ p := by
  rw [pow_add,← mul_assoc]
  apply Nat.mul_le_mul_right
  calc
    _ ≤ t * (1024*n) := Nat.mul_le_mul_left _ ((scale_hi hr).trans
      (Nat.mul_le_mul_left _ hn))
    _ = _ := by ring

def Shapes.rate (F : Shapes) := 120000+2048*(F.P.multiplier+F.Q.multiplier+F.B.multiplier)
def Shapes.small (F : Shapes) (n r : ℕ) := F.rate*n*scale r^8
def Shapes.large (F : Shapes) (n r : ℕ) := F.rate*n*scale r^11

variable (F : Shapes) (hr : 0 < r) (hn : r ≤ n)
include hr hn

def smallMiddle : Product K (outer r) (outer r) (inner r) (F.small n r) := by
  apply (F.P.ofScale ⟨by decide,by decide,by decide⟩ (scale_pos r)
    (scale_le _ (by decide : 6 ≤ 10)) le_rfl (inner_le r)).limit
  refine (ceiling hr hn F.P.multiplier 8).trans ?_
  unfold Shapes.small Shapes.rate
  apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_right; omega

def smallLeft : Product K r (outer r) (outer r) (F.small n r) := by
  apply (F.P.ofScale ⟨by decide,by decide,by decide⟩ (scale_pos r)
    (scale_lo r) le_rfl le_rfl).limit
  refine (ceiling hr hn F.P.multiplier 8).trans ?_
  unfold Shapes.small Shapes.rate
  apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_right; omega

def smallRight : Product K (outer r) n (outer r) (F.small n r) := by
  let g := F.Q.ofScale (K := K) ⟨by decide,by decide,by decide⟩ (scale_pos r)
    (m := outer r) (k := outer r) le_rfl (scale_lo r) le_rfl
  let h := g.limit (ceiling hr le_rfl F.Q.multiplier 8)
  apply (strip hr hn (scale_le _ (by decide : 6 ≤ 8)) (scale_le _ (by decide : 6 ≤ 8))
    (outer_hi hr) (Nat.pow_pos (scale_pos _)) h).limit
  unfold Shapes.small Shapes.rate
  apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_right; omega

def fullRight : Product K r n (outer r) (F.large n r) := by
  let g := F.B.ofScale (K := K) ⟨by decide,by decide,by decide⟩ (scale_pos r)
    (k := outer r) (scale_lo r) (scale_lo r) le_rfl
  let h := g.limit (ceiling hr le_rfl F.B.multiplier 11)
  apply (strip hr hn ((scale_lo _).trans (scale_le _ (by decide : 10 ≤ 11)))
    (scale_le _ (by decide : 6 ≤ 11)) (by omega) (Nat.pow_pos (scale_pos _)) h).limit
  unfold Shapes.large Shapes.rate
  apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_right; omega

end WLMI.MM
end
