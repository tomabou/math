import WLMI.Products.PriceScaling

/-! # The search and matrix setup fit under one block of the large product -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open Weave Filter Function Finset
open scoped Classical

open Model Model.Build WLMI.Flag
variable {K L : Type} [Field K] [DecidableEq K] [Field L] [DecidableEq L]
  {l m n t d a b c E H B w J i j r u v : ℕ}

open Power
namespace Factory
variable (F : Factory) {P R q z T : ℕ}

def radius (d T w : ℕ) := T + Tile.height F.c d w

def extra (d T J : ℕ) :=
  (F.depth (2*J))^d * ((Tile.pad F.a d T+1)*(Tile.pad F.b d T+1))

def volume (d T J m n : ℕ) := F.extra d T J * (m*n)
def stretch (d t : ℕ) := 2^(d*t)

structure Scale (d T : ℕ) : Prop where
  positive : 1 ≤ d
  threshold : F.size ≤ T
  fits : ∀ t ≥ T, F.setup t + F.N t + (F.N t)^2 + (F.N t)^3 ≤ stretch d t

theorem scaling : ∃ d T, F.Scale d T := by
  have e := F.absorb ((((smallPoly F.f).add Poly.nat).add (Poly.nat.pow 2)).add (Poly.nat.pow 3))
  obtain ⟨d,g⟩ := e
  obtain ⟨T,hT⟩ := eventually_atTop.mp g
  refine ⟨d+1,T+F.size,Nat.succ_pos _,Nat.le_add_left ..,?_⟩
  intro t ht
  apply (hT t (by omega)).trans
  unfold stretch
  rw [mul_comm _ t,pow_mul]
  exact Nat.pow_le_pow_right (by positivity) (Nat.le_succ _)

theorem depth_poly : Poly (fun J => F.depth (2*J)) :=
  ((Poly.const 2).mul Poly.nat).pow F.E

theorem extra_poly (d T : ℕ) : Poly (F.extra d T) :=
  (F.depth_poly.pow d).mul (Poly.const _)

theorem extra_pos (d T : ℕ) (hj : 1 ≤ J) : 1 ≤ F.extra d T J := by
  unfold extra depth
  exact Nat.mul_pos (pow_pos (pow_pos (by omega : 0 < 2*J) _) _) (by positivity)

theorem volume_large (d T : ℕ) (hj : 1 ≤ J) (m n : ℕ) :
    m*n ≤ F.volume d T J m n :=
  Nat.le_mul_of_pos_left _ (F.extra_pos d T hj)

theorem radius_small (e : F.Scale d T) (hT : T ≤ J) (hw : w ≤ 2^J) :
    F.radius d T w ≤ 2*J := by
  unfold radius
  have h := Tile.short F.rate.1 e.positive hw
  omega

theorem expanded {x a r s : ℕ} (e : F.Scale d T) (hw : 1 ≤ w)
    (h : s*(a+1) ≤ r*F.c) (hs : 1 ≤ s) (hx : w^r ≤ m^s)
    (hr : 1 ≤ x) (hi : x ≤ 2^(a*F.radius d T w)) :
    let q := stretch d (F.radius d T w)
    m ≤ x^d*Power.copies q m x d ∧ x^d*Power.copies q m x d ≤ (Tile.pad a d T+1)*m := by
  dsimp only
  set q := stretch d (F.radius d T w)
  unfold Power.copies
  rw [mul_add]
  constructor
  · have fv : 1 ≤ q := Nat.one_le_pow _ _ (by decide)
    have e := Nat.mod_lt m (Nat.pow_pos (n:=d) hr)
    have f := Nat.mod_add_div m (x^d)
    have g := Nat.le_mul_of_pos_right (x^d) fv
    omega
  · rw [add_mul,one_mul]
    apply Nat.add_le_add _ (Nat.mul_div_le _ _)
    apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hi _)).trans
    unfold q stretch
    rw [← pow_mul,← pow_add,show a*F.radius d T w*d+d*F.radius d T w =
      (a+1)*d*F.radius d T w by ring]
    exact Tile.scale F.rate.1 e.positive hw h hs hx T

end Factory
end WLMI.Design
end

/-! # Space accounting for an arbitrary result of the verified search -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open Weave Filter Function Finset
open scoped Classical

open Model Model.Build WLMI.Flag
variable {K L : Type} [Field K] [DecidableEq K] [Field L] [DecidableEq L]
  {l m n t d a b c E H B w J i j r u v : ℕ}

open Power
namespace Factory
variable (F : Factory) {P R q z T : ℕ}

theorem tall (e : F.Scale d T) (hj : 1 ≤ J) (hw : 1 ≤ w)
    (hw₁ : w^200 ≤ m^93) (hn : 1 ≤ n) :
    stretch d (F.radius d T w) ≤ F.volume d T J m n := by
  have h := Tile.scale F.rate.1 e.positive hw F.rate.2.1 (by decide) hw₁ T
  have he : 0 < F.depth (2*J)^d := by unfold depth; positivity
  unfold stretch
  apply le_trans _ (le_trans (b:=Tile.pad F.a d T*m) h _)
  · apply Nat.pow_le_pow_right (by decide)
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  · apply Nat.mul_le_mul _ (Nat.le_mul_of_pos_right m hn)
    apply le_trans _ (Nat.le_mul_of_pos_left _ he)
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

theorem occupied {x y : ℕ}
    (h : t ≤ 2*J) (a : H ≤ F.depth t*(x*y))
    (h₁ : x^d*i ≤ (Tile.pad F.a d T+1)*m)
    (h₂ : y^d*j ≤ (Tile.pad F.b d T+1)*n) :
    H^d*(i*j) ≤ F.volume d T J m n := by
  calc
    _ ≤ (F.depth (2*J)*(x*y))^d*(i*j) := Nat.mul_le_mul_right _
      (Nat.pow_le_pow_left (a.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h F.E))) _)
    _ = F.depth (2*J)^d * (x^d*i * (y^d*j)) := by rw [mul_pow,mul_pow]; ring
    _ ≤ F.depth (2*J)^d * (((Tile.pad F.a d T+1)*m) * ((Tile.pad F.b d T+1)*n)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul h₁ h₂)
    _ = _ := by unfold volume extra; ring

theorem qualified (e : F.Scale d T) (hw : 1 ≤ w)
    (hw₁ : w^200 ≤ m^93) (hw₂ : w^2 ≤ n)
    (h : F.radius d T w ≤ 2*J) (hl : 0 < l) (hs : 2*J ≤ l) :
    F.Qualified (F.radius d T w) d (F.volume d T J m n) m n w
      (stretch d (F.radius d T w)) hl := by
  intro K _ _ s
  set t := F.radius d T w
  have ht : T ≤ t := Nat.le_add_right ..
  set p := F.find t hl s.val
  obtain ⟨f,hs₁,hs₂⟩ := F.valid (e.threshold.trans ht) hl (h.trans hs) s
  change FitsBox p.1.1 p.1.2.1 p.1.2.2 (F.N t) (F.bounds t) at f
  obtain ⟨hz,hzx,hzy,hx,hy,hxy,hyz,hxz,ha,he,hr⟩ := f
  have xp := hz.trans hzx
  have yp := hz.trans hzy
  have ex := F.expanded e hw F.rate.2.1 (by decide) hw₁ xp hx
  have ey := F.expanded (r:=2) (s:=1) (a:=F.b) e hw
    (by simpa using F.rate.2.2) (by decide) (by simpa using hw₂) yp hy
  have hh : p.1.2.2 ≤ stretch d t := he.trans (by have := e.fits t ht; omega)
  refine ⟨xp,yp,(Nat.mul_pos xp yp).trans_le hxy,he,hr,ex.1,ey.1,
    Tile.enough F.rate.1 e.positive w T,hh.trans (Nat.le_add_right ..),
    hh.trans (Nat.le_add_right ..),?_,hs₁,hxy,hyz,hxz,hs₂⟩
  exact F.occupied h ha ex.2 ey.2

end Factory
end WLMI.Design
end

/-! # Rectangular multiplication with search, setup and all generated wiring charged -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open Weave Filter Function Finset
open scoped Classical

open Model Model.Build WLMI.Flag
variable {K L : Type} [Field K] [DecidableEq K] [Field L] [DecidableEq L]
  {l m n t d a b c E H B w J i j r u v : ℕ}

open Power
namespace Factory
variable (F : Factory) {P R q z T : ℕ}

def overhead (d T J : ℕ) := bill 1 d (F.depth (2*J)) 1 1 1 1 1 * F.extra d T J

theorem overhead_poly (d T : ℕ) : Poly (F.overhead d T) :=
  (bill_poly d F.depth_poly).mul (F.extra_poly d T)

theorem price_bound (e : F.Scale d T) (hj : 1 ≤ J)
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hw : 1 ≤ w) (hw₁ : w^200 ≤ m^93) (hw₂ : w^2 ≤ n)
    (h : F.radius d T w ≤ 2*J) :
    F.price (F.radius d T w) d (F.volume d T J m n) m n w ≤
      F.overhead d T J * (m*n) := by
  set t := F.radius d T w
  set P := F.volume d T J m n
  have g : m*n ≤ P := F.volume_large d T hj m n
  have gi := ((e.fits t (Nat.le_add_right ..)).trans (F.tall e hj hw hw₁ hn))
  have hwm : w ≤ m := by
    apply (Nat.pow_le_pow_iff_left (by decide : 93 ≠ 0)).mp
    exact (Nat.pow_le_pow_right hw (by decide : 93 ≤ 200)).trans hw₁
  have hwn : w ≤ n := (Nat.le_self_pow (by decide : 2 ≠ 0) w).trans hw₂
  have h₁ := (Nat.le_mul_of_pos_right m hn).trans g
  have h₂ := (Nat.le_mul_of_pos_left n hm).trans g
  have h₃ := (Nat.mul_le_mul_left m hwn).trans g
  have h₄ := (Nat.mul_le_mul_right n hwm).trans g
  apply (bill_bound (u:=F.setup t) (N:=F.N t) (hm.trans h₁) (by omega) h₁ h₂ g h₃ h₄
      (by omega) (by omega) (by omega) d (F.depth t)).trans
  unfold overhead
  rw [mul_assoc]
  apply Nat.mul_le_mul_right
  unfold bill calcPrice amplifyCost chainCost depth
  gcongr

theorem grant (e : F.Scale d T) (hj : 1 ≤ J) (hT : T ≤ J) (hl : 2*J ≤ l)
    (f : F.overhead d T J ≤ J^B) :
    JointFast l J B := by
  intro m n w hm hn hw _ sn a b
  have sw := (Nat.le_self_pow (by decide : 2 ≠ 0) w).trans (b.trans sn)
  have h := F.radius_small e hT sw
  have hp : 0 < F.volume d T J m n :=
    (Nat.mul_pos hm hn).trans_le (F.volume_large _ _ hj m n)
  have hl' : 0 < l := by omega
  have qual := F.qualified e hw a b h hl' hl
  have bound := (F.price_bound e hj hm hn hw a b h).trans (Nat.mul_le_mul_right _ f)
  exact ⟨⟨(F.commonLeft hp hl' qual).limit bound⟩,
    ⟨(F.commonRight hp hl' qual).limit bound⟩⟩

end Factory

theorem generated_products :
    ∃ D N : ℕ, ∀ J ≥ N, ∀ {l : ℕ}, 2*J ≤ l → JointFast l J D := by
  obtain ⟨F⟩ := factory
  obtain ⟨d,T,e⟩ := F.scaling
  obtain ⟨D,h⟩ := F.overhead_poly d T
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  exact ⟨D,1+T+N,fun J hJ _ hl => F.grant e (by omega) (by omega) hl (hN J (by omega))⟩

end WLMI.Design
end
