import WLMI.Recursion.LongSolve
import WLMI.Pairs.SkinInput
import WLMI.Products.SemiUniform

/-! # From the two matrices to the dimensions of the outer paired problem -/

noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Epilogue
open LV Model Dummy Border Skin.Final Flag.Tiers
variable {K : Type} [Field K] [DecidableEq K] {r n u d a b l t D N J H B L i k : ℕ}

def scaleLog (N n : ℕ) := N+128*(128*height n+4)
def alpha (N : ℕ) := N+300000
def beta (N : ℕ) := 201*alpha N
def width (N n : ℕ) := samples (scaleLog N n)
def side (r : ℕ) := Spine.side (rank r)

structure Domain (r n : ℕ) : Prop where
  pos : 0 < r
  fit : r ≤ n
  high : n ≤ r^6

def Thick (r n : ℕ) := 2^1000 ≤ rank r ∧ 30000*(128*height n) ≤ side r

namespace Domain
variable (h : Domain r n)
include h

theorem len : 0 < n := h.pos.trans_le h.fit
theorem height_bound : height n ≤ 16*logR r := by
  have := log_bound h.high; have := log_pos h.pos; unfold height; omega

theorem scale_bound (N : ℕ) : scaleLog N n+4 ≤ alpha N*logR r := by
  have := h.height_bound; have := log_pos h.pos
  have := Nat.le_mul_of_pos_right N (log_pos h.pos)
  unfold scaleLog alpha; ring_nf; omega

theorem width_bound (N : ℕ) : width N n+1 ≤ beta N*logR r := by
  have ha := h.scale_bound N
  unfold width beta samples; ring_nf at ha ⊢; omega

theorem extended : 0 < rank r ∧ rank r ≤ Dummy.size r n :=
  ⟨by unfold rank; have := h.pos; omega,by unfold rank Dummy.size Dummy.extra Pairs; have := h.fit; omega⟩

theorem region (hg : Thick r n) (N : ℕ) :
    Skin.Long.Region (Dummy.size r n) (rank r) (side r) (height n) (scaleLog N n) := by
  obtain ⟨hr,hn⟩ := h.extended
  exact ⟨⟨hr.trans_le hn,by have := height_le h.fit; unfold dim at *; omega,by unfold scaleLog; omega⟩,
    hr,hn,Spine.side_lo _,Spine.side_hi hr,hg.2,hg.1⟩

theorem size : Dummy.size r n ≤ rank r*(side r)^100 := by
  have hr : r ≤ side r^20 := le_trans (by unfold rank; omega) (Spine.side_lo (rank r))
  calc
    _ ≤ 578*n := size_le h.fit
    _ ≤ 578*(r^5*r) := Nat.mul_le_mul_left _ (by rw [← pow_succ]; exact h.high)
    _ = rank r * r^5 := by unfold rank; ring
    _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hr 5).trans_eq (by rw [← pow_mul]))

theorem side_le : (side r)^30 ≤ (2^45*578*50)*(r*MM.root r) := by
  have hr := h.extended.1
  exact (Skin.Local.large hr).trans ((Nat.mul_le_mul_left _ (root h.pos hr le_rfl)).trans_eq
    (by unfold rank; ring))

end Domain

def loss (N r n : ℕ) :=
  let e := Skin.Long.risk (height n) (scaleLog N n) 100
  Dummy.size r n+(e+e)

theorem half (h : Domain r n) (N : ℕ) : 2*loss N r n ≤ 2^width N n := by
  let J := height n
  let L := scaleLog N n
  have hl : 128*(128*J+4) ≤ L := by unfold L J scaleLog; omega
  have hx : Dummy.size r n ≤ 2^J := by
    have := height_le h.fit; unfold dim at *; unfold J; omega
  have hy : 2^J ≤ risk L 6 := Nat.pow_le_pow_right (by decide)
    (show J ≤ (20+6*6)*(L+4) by omega)
  have he := Skin.Long.end_risk hl (show 100 ≤ 100 by decide)
  have hz : 2^3*risk L 6 ≤ 2^samples L := by
    unfold risk samples
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  change 2*(Dummy.size r n+(Skin.Long.risk J L 100+Skin.Long.risk J L 100)) ≤ 2^samples L
  omega

end WLMI.Epilogue
end

/-! # A single pair of logarithmic constants for all fields -/

noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Epilogue
open LV Model Dummy Border Skin.Final Flag.Tiers
variable {K : Type} [Field K] [DecidableEq K] {r n u d a b l t D N J H B L i k : ℕ}

structure Resources where
  f : Sharp
  w : Spine.Supply
  m : MM.Shapes
  q : MM.Square
  D : ℕ
  N : ℕ
  thin : ∀ J ≥ N, ∀ {l : ℕ},
    2*J ≤ l → Menu.Stock l J (J^D)

set_option exponentiation.threshold 2251 in
theorem resources : Nonempty Resources := by
  obtain ⟨Q⟩ := MM.square_exists
  obtain ⟨M⟩ := MM.shapes
  obtain ⟨W⟩ := Spine.supply
  obtain ⟨t,d,h,g,⟨f⟩⟩ := MM.sharp_square_seed
  obtain ⟨D,N,H⟩ := WLMI.Design.generated_products
  exact ⟨⟨⟨t,d,h,g,f⟩,W,M,Q,D,N,fun J h _ e => Menu.Stock.ofFast (H J h e)⟩⟩

namespace Resources
variable (R : Resources)

def constant := 1000000000000+1000*alpha R.N+Skin.Local.speed R.f R.w R.m R.q
def basis (r : ℕ) := R.constant * logR r
def degree := Skin.Long.exponent R.D 100
def bound := 578*(2^45*578*50)*R.constant^R.degree

theorem large : 40 ≤ R.degree := by unfold degree Skin.Long.exponent; omega

theorem rates (h : Domain r n) :
    Skin.Long.Rates R.f R.w R.m R.q (scaleLog R.N n) (R.basis r) := by
  have h₁ : R.constant ≤ R.basis r := Nat.le_mul_of_pos_right _ (log_pos h.pos)
  have h₂ := Nat.mul_le_mul_left 1000 (h.scale_bound R.N)
  refine ⟨by unfold constant at h₁; omega,?_,by unfold constant at h₁; omega⟩
  rw [← mul_assoc] at h₂
  exact h₂.trans (Nat.mul_le_mul_right _ (by unfold constant; omega))

theorem raw (h : Domain r n) :
    Dummy.size r n * Skin.Long.budget (R.basis r) (side r) R.D 100 ≤
      LV.budget R.bound R.degree n r := by
  change _ * ((R.constant * logR r)^R.degree * _) ≤ _
  exact (Nat.mul_le_mul (size_le h.fit) (Nat.mul_le_mul_left _ h.side_le)).trans_eq
    (by unfold bound LV.budget; rw [mul_pow]; ring)

def package (h : Domain r n) (hg : Thick r n) :
    Skin.Split.CallBound (Dummy.size r n) (rank r) (width R.N n)
      (Skin.Long.plan (height n) (scaleLog R.N n) 100) none
      (budget R.bound R.degree n r) (Skin.Long.risk (height n) (scaleLog R.N n) 100)
      (budget R.bound R.degree n r) := by
  let hw : Menu.Stock (width R.N n) (scaleLog R.N n) ((scaleLog R.N n)^R.D) := R.thin (scaleLog R.N n) (by unfold scaleLog; omega)
    (show 2*scaleLog R.N n ≤ width R.N n by unfold width samples; omega)
  have ha := (R.rates h).solve (h.region hg R.N) hw (by decide : 100 ≤ 100) h.size
  unfold Skin.Long.Whole at ha
  exact ha.weaken (R.raw h) le_rfl (R.raw h)

end Resources
end WLMI.Epilogue
end

/-! # Preparation and two calls for recovering the dual certificate -/

noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Epilogue
open LV Model Dummy Border Skin.Final Flag.Tiers
variable {K : Type} [Field K] [DecidableEq K] {r n u d a b l t D N J H B L i k : ℕ}
namespace Resources
variable (R : Resources)

def initial := offset R.q R.bound + 200*578*beta R.N

theorem entry (h : Domain r n) :
    needed (Dummy.size r n) (rank r) (width R.N n) (firstTime R.q n r)
      (budget R.bound R.degree n r) ≤ budget R.initial R.degree n r := by
  have hp := log_pos h.pos
  have hu : volume n r 34 ≤ volume n r R.degree :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp (by have := R.large; omega))
  have ht := (first_time R.q h.pos h.fit).trans (Nat.mul_le_mul_left _ hu)
  have hs := size_le h.fit
  have ha := size_volume h.pos n R.degree
  have hn := Nat.le_mul_of_pos_right n h.pos
  have hr := h.pos
  have := h.len
  have hv : (Dummy.size r n+1)*(rank r+1) ≤ 579*579*volume n r R.degree := by
    unfold rank
    exact (Nat.mul_le_mul (by omega : Dummy.size r n+1 ≤ 579*n)
      (by omega : 578*r+1 ≤ 579*r)).trans ((le_of_eq (show 579*n*(579*r)=579*579*(n*r) by ring)).trans
      (Nat.mul_le_mul_left _ ha))
  have hw : width R.N n ≤ beta R.N * logR r^R.degree := by
    apply le_trans (Nat.le_succ _)
    exact (h.width_bound R.N).trans (Nat.mul_le_mul_left _
      (Nat.le_self_pow (by have := R.large; omega) _))
  have hx : Dummy.size r n*width R.N n ≤ 578*beta R.N*volume n r R.degree := by
    refine (Nat.mul_le_mul hs hw).trans ?_
    have hy := hn.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos (Nat.sqrt r)))
    unfold volume MM.root
    exact le_trans (le_of_eq (by
      show 578*n*(beta R.N*logR r^R.degree) = 578*beta R.N*(n*logR r^R.degree)
      ring)) (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hy))
  have hh : 0 < n*r := Nat.mul_pos h.len h.pos
  rw [as_volume]
  unfold needed openFee initial offset
  rw [as_volume]
  ring_nf at ht hv hx ⊢; omega

mirror_code WLMI.Skin.Final.startKit

def uniform_candidate (h : Domain r n) (hg : Thick r n) :
    {p : ∀ o : Twin.World, Candidate o.El r (Dummy.size r n) (width R.N n)
        (loss R.N r n) (budget R.initial R.degree n r) // coherent% p} := by
  let packet := submit (fun o => startKit (K:=o.El) R.q h.pos n) (by together [])
    (by unfold rank; omega : r ≤ rank r) (R.package h hg)
  let q := packet.val
  have hq : coherent% q := packet.property
  refine ⟨fun o => (q o).limit (R.entry h),?_⟩
  together [hq]

end Resources
end WLMI.Epilogue
end
