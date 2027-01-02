import NR15.Root.HiRate
import NR15.Control.Price
import NR15.Root.HiTrigger

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 NR53.Branched Finset NR15.Tier NR15.Tier.Market NR15.Digit NR15.Flag.Aux.Epoch
open scoped Classical

open NR15.Flag.Aux
variable {F : Type} [Field F] [DecidableEq F] {H : Kit F}
    {v w : Body F} {t : Stage F} {I X D Y : Type} {δ : ℝ} {c k l : ℕ}

namespace Growth
open NR15.Control (Plan)
open NR15.Cost (beta rootRate)
variable {g r j m d : ℕ} {μ : ℝ}

def Poly (f : Stage F → ℕ) := ∃ j, ∀ t, f t ≤ t.limit j

theorem two (t : Stage F) : 2 ≤ logFactor (t.x.pairs+t.x.rows) := by
  have := t.bounds
  exact (show 2 ≤ logFactor 2 by decide).trans (logFactor_mono (by omega))

theorem cost (t : Stage F) (j : ℕ) : t.limit j ≤ logFactor (t.pairs+t.rows)^j :=
  Nat.pow_le_pow_left (logFactor_mono (by unfold Stage.pairs Stage.rows;omega)) _

namespace Poly
variable {f e : Stage F → ℕ}

theorem mono (p : Poly f) (q : ∀ t, e t ≤ f t) : Poly e := by
  obtain ⟨k,h⟩ := p
  exact ⟨k,fun t => (q t).trans (h t)⟩

theorem mul (p : Poly f) (q : Poly e) : Poly (fun t => f t*e t) := by
  obtain ⟨k,h⟩ := p
  obtain ⟨l,w⟩ := q
  refine ⟨k+l,fun t => (Nat.mul_le_mul (h t) (w t)).trans ?_⟩
  unfold Stage.limit lag
  rw [pow_add]

theorem const (c : ℕ) : Poly (F:=F) (fun _ => c) := by
  refine ⟨c,fun t => ?_⟩
  have e : c < 2^c := by
    induction c with
    | zero => decide
    | succ n ih => rw [pow_succ];omega
  exact e.le.trans (Nat.pow_le_pow_left (two t) _)

theorem add (p : Poly f) (q : Poly e) : Poly (fun t => f t+e t) := by
  obtain ⟨k,h⟩ := p
  obtain ⟨l,w⟩ := q
  refine ⟨max k l + 1, fun t => ?_⟩
  have z : f t ≤ t.limit (max k l) :=
    (h t).trans (Nat.pow_le_pow_right (logFactor_pos _) (le_max_left ..))
  have u : e t ≤ t.limit (max k l) :=
    (w t).trans (Nat.pow_le_pow_right (logFactor_pos _) (le_max_right ..))
  refine (Nat.add_le_add z u).trans ?_
  unfold Stage.limit lag
  rw [pow_succ,← mul_two]
  exact Nat.mul_le_mul_left _ (two t)

theorem pow (p : Poly f) (n : ℕ) : Poly (fun t => f t ^ n) := by
  obtain ⟨k,h⟩ := p
  refine ⟨k*n,fun t => (Nat.pow_le_pow_left (h t) n).trans ?_⟩
  unfold Stage.limit lag
  rw [pow_mul]

theorem lag (k : ℕ) : Poly (F:=F) (fun t => t.limit k) := ⟨k,fun _ => le_rfl⟩

theorem log (p : Poly f) (q : ∀ t, e t ≤ f t * (t.x.pairs+t.x.rows)) :
    Poly (fun t => logFactor (e t)) :=
  ((p.add (const 1)).mul (lag 1)).mono (fun t => by
    simpa only [Stage.limit,Digit.lag,pow_one] using logFactor_scale (q t))

theorem scale : Poly (stretch (F:=F)) :=
  (const 2097152).mul ((const 6).log (fun t => by have := t.bounds;omega))

end Poly

def scale (t : Stage F) := 33554432*(stretch t)^2

theorem scale_poly : Poly (scale (F:=F)) := (Poly.const _).mul (Poly.scale.pow 2)

theorem scale_one (t : Stage F) : 1 ≤ scale t :=
  Nat.mul_pos (by decide) (pow_pos (stretch_pos _) _)

theorem span (t : Stage F) : total (size t) ≤ scale t * t.pairs := by
  change wide t * _ ≤ 33554432 * _ * _
  rw [mul_right_comm 33554432]
  apply Nat.mul_le_mul_right
  have := t.bounds
  have x : t.x.pairs ≤ t.pairs := by unfold Stage.pairs; omega
  unfold wide
  omega

theorem rank_le (t : Stage F) : rank (size t) ≤ scale t * t.rows := by
  change high t * _ ≤ 33554432 * _ * _
  rw [mul_right_comm 33554432]
  apply Nat.mul_le_mul_right
  have := t.bounds
  unfold high
  omega

theorem radius_le (t : Stage F) :
    (radius (size t):ℝ) ≤ (scale t:ℝ) * Real.sqrt t.rows := by
  have h : (h₀ t:ℝ) ≤ 2 * Real.sqrt t.rows := by
    have f : (2:ℝ) * Real.sqrt t.rows ≥ 0 := by positivity
    have v := Real.sq_sqrt (show (0:ℝ) ≤ t.rows by positivity)
    nlinarith only [Nat.cast_nonneg (α:=ℝ) (h₀ t), f, v, show (h₀ t:ℝ)^2 ≤ 4*t.rows by exact_mod_cast h₀_upper t]
  have u : 2*stretch t ≤ scale t := by
    unfold scale
    refine le_trans (Nat.mul_le_mul_left 2 (Nat.le_self_pow (by decide : 2 ≠ 0) (stretch t))) ?_
    exact Nat.mul_le_mul_right _ (by decide)
  change ((↑(h₀ t*stretch t:ℕ)):ℝ) ≤ _
  rw [Nat.cast_mul]
  refine (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast u) (by positivity)

theorem work (j : ℕ) :
    Poly (F:=F) (fun t => Epoch.factor j (total (size t))) := by
  have a (t : Stage F) :
      total (size t) ≤ scale t*6 * (t.x.pairs+t.x.rows) := by
    rw [mul_assoc]
    exact (span t).trans (Nat.mul_le_mul_left _ (by have := t.bounds;omega))
  exact (Poly.const (j+1)).mul (((scale_poly.mul (Poly.const 6)).log a).pow j)

def index (d : ℕ) (μ : ℝ) := ⌈beta (d+1)+μ⌉₊
def multiplier (d : ℕ) (μ : ℝ) (j : ℕ) (t : Stage F) :=
  Epoch.factor j (total (size t)) * scale t ^ index d μ * scale t * scale t * scale t

theorem degree (d : ℕ) (μ : ℝ) (j : ℕ) :
    ∃ r, ∀ t : Stage F, 4*multiplier d μ j t ≤ logFactor (t.pairs+t.rows)^r := by
  have q : Poly (F:=F) (fun t => 4*multiplier d μ j t) :=
    (Poly.const 4).mul (((((work j).mul (scale_poly.pow (index d μ))).mul
      scale_poly).mul scale_poly).mul scale_poly)
  obtain ⟨r,v⟩ := q
  exact ⟨r,fun t => (v t).trans (cost t r)⟩

end Growth
end NR15.Root.High

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 NR53.Branched Finset NR15.Tier NR15.Tier.Market NR15.Digit NR15.Flag.Aux.Epoch
open scoped Classical

open NR15.Flag.Aux
variable {F : Type} [Field F] [DecidableEq F] {H : Kit F}
    {v w : Body F} {t : Stage F} {I X D Y : Type} {δ : ℝ} {c k l : ℕ}

namespace Growth
open NR15.Control (Plan)
open NR15.Cost (beta rootRate)
variable {g r j m d : ℕ} {μ : ℝ}

variable (t : Stage F) (h : 0 ≤ δ) (q : δ ≤ μ)
local notation "n₀" => ((total (size t)):ℝ)
local notation "r₀" => ((rank (size t)):ℝ)
local notation "h₁" => ((radius (size t)):ℝ)
local notation "n₁" => ((Stage.pairs t):ℝ)
local notation "r₁" => ((Stage.rows t):ℝ)
local notation "Z" => ((scale t):ℝ)
local notation "D" => ((Epoch.factor l (total (size t))):ℝ)
local notation "E" => ((index d μ):ℝ)
local notation "U" => ((multiplier d μ l t):ℝ) * n₁

theorem factor_bound (h : j ≤ l) :
    (logFactor (wide t):ℝ)^j ≤ D := by
  have a : logFactor (wide t)^j ≤ Epoch.factor l (total (size t)) :=
    (Nat.pow_le_pow_left (logFactor_mono (wide_total t)) _).trans
      ((one_mul _).ge.trans (Glide.expense (Nat.succ_pos _) h))
  exact_mod_cast a

theorem rbound : 1 ≤ r₁ := by exact_mod_cast t.bounds.2.1

theorem bound_r : r₀ ≤ Z*r₁ := by exact_mod_cast rank_le t
theorem bound_n : n₀ ≤ Z*n₁ := by exact_mod_cast span t
theorem bound_z : 1 ≤ Z := by exact_mod_cast scale_one t

theorem powered {w v : ℝ} (a : 0 ≤ w) (e : w ≤ E) (b : w ≤ v) :
    r₀^w ≤ Z ^ index d μ * r₁^v := by
  refine (Real.rpow_le_rpow (by positivity) (bound_r t) a).trans ?_
  rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_natCast]
  exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le (bound_z t) e)
    (Real.rpow_le_rpow_of_exponent_le (rbound t) b) (by positivity) (by positivity)

theorem dominant :
    D * Z ^ index d μ * Z * Z * Z * n₁ = U := by
  unfold multiplier
  push_cast
  rfl

include h q

theorem bound_unit (b : j ≤ l) :
    Epoch.unit δ j (size t) ≤ D * (Z ^ index d μ * r₁^μ) := by
  have e : δ ≤ E := q.trans (le_trans
    (le_add_of_nonneg_left (by linarith only [Cost.beta_gt (d+1)])) (Nat.le_ceil _))
  exact mul_le_mul (Nat.cast_le.mpr (Glide.dominant b)) (powered t h e q)
    (by positivity) (Nat.cast_nonneg _)

theorem small (b : j ≤ l) :
    Epoch.rate δ j (size t) ≤ U * r₁^(beta (d+1)-1/2+μ) := by
  rw [Epoch.rate,Nat.cast_mul]
  have x := mul_le_mul (bound_unit t h q (d:=d) b)
    (mul_le_mul (bound_n t) (bound_r t) (by positivity) (by positivity))
    (by positivity) (by positivity)
  refine x.trans ?_
  rw [←dominant]
  have p : r₁^μ * r₁ ≤ r₁^(beta (d+1)-1/2+μ) := by
    rw [←Real.rpow_add_one (by have := rbound t; linarith : r₁ ≠ 0)]
    exact Real.rpow_le_rpow_of_exponent_le (rbound t)
      (by linarith only [Cost.beta_gt (d+1)])
  have z := mul_le_mul_of_nonneg_left
    (p.trans (le_mul_of_one_le_left (by positivity) (bound_z t)))
    (show 0 ≤ D * Z ^ index d μ * Z * Z * n₁ by positivity)
  linarith only [z]

theorem rate (b : j ≤ l) (o : 0 < g) :
    Epoch.rate δ j (size t) ≤ U * rootRate d μ t.rows g := by
  refine (small t h q b).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact le_mul_of_one_le_right (by positivity)
    (by rw [Real.sqrt_eq_rpow]; exact Real.one_le_rpow (by exact_mod_cast o) (by norm_num))

theorem large (b : j ≤ l) :
    Epoch.reserve δ j (size t) ≤ U * rootRate d μ t.rows t.rows := by
  rw [Epoch.reserve,Epoch.rate,Nat.cast_mul]
  have x := mul_le_mul (mul_le_mul (bound_unit t h q (d:=d) b)
    (mul_le_mul (bound_n t) (bound_r t) (by positivity) (by positivity))
    (by positivity) (by positivity)) (radius_le t) (by positivity) (by positivity)
  refine x.trans ?_
  rw [←dominant,rootRate]
  have p : r₁^μ * r₁ ≤ r₁^(beta (d+1)-1/2+μ) := by
    rw [←Real.rpow_add_one (by have := rbound t; linarith : r₁ ≠ 0)]
    exact Real.rpow_le_rpow_of_exponent_le (rbound t)
      (by linarith only [Cost.beta_gt (d+1)])
  have z := mul_le_mul_of_nonneg_left p
    (show 0 ≤ D * Z ^ index d μ * Z * Z * Z * n₁ * Real.sqrt r₁ by positivity)
  linarith only [z]

theorem moved (b : j ≤ l) :
    Epoch.unit δ j (size t) * (n₀*h₁) ≤ U * r₁^(1/2+μ) := by
  have x := mul_le_mul (bound_unit t h q (d:=d) b)
    (mul_le_mul (bound_n t) (radius_le t) (by positivity) (by positivity))
    (by positivity) (by positivity)
  refine x.trans ?_
  rw [←dominant,Real.rpow_add (zero_lt_one.trans_le (rbound t)),←Real.sqrt_eq_rpow]
  have z := mul_le_mul_of_nonneg_left (bound_z t)
    (show 0 ≤ D * Z ^ index d μ * Z * Z * n₁ * Real.sqrt r₁ * r₁^μ by positivity)
  linarith only [z]

theorem allowance_bound (b : j ≤ l) (o : 0 < g) (f : ℕ) :
    allowance δ j t f ≤ U * (rootRate d μ t.rows g + r₁^(1/2+μ)*f) := by
  have u := rate t h q (d:=d) b o
  have v := mul_le_mul_of_nonneg_right (moved t h q (d:=d) b) (Nat.cast_nonneg (α:=ℝ) f)
  unfold allowance
  dsimp only
  unfold Epoch.rate at u
  push_cast at u ⊢
  linarith only [u,v]

end Growth
end NR15.Root.High

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 NR53.Branched Finset NR15.Tier NR15.Tier.Market NR15.Digit NR15.Flag.Aux.Epoch
open scoped Classical

open NR15.Flag.Aux
variable {F : Type} [Field F] [DecidableEq F] {H : Kit F}
    {v w : Body F} {t : Stage F} {I X D Y : Type} {δ : ℝ} {c k l : ℕ}

namespace Growth
open NR15.Control (Plan)
open NR15.Cost (beta rootRate)
variable {g r j m d : ℕ} {μ : ℝ}

variable (t : Stage F) (h : 0 ≤ δ) (q : δ ≤ μ)
local notation "n₀" => ((total (size t)):ℝ)
local notation "r₀" => ((rank (size t)):ℝ)
local notation "h₁" => ((radius (size t)):ℝ)
local notation "n₁" => ((Stage.pairs t):ℝ)
local notation "r₁" => ((Stage.rows t):ℝ)
local notation "Z" => ((scale t):ℝ)
local notation "D" => ((Epoch.factor l (total (size t))):ℝ)
local notation "E" => ((index d μ):ℝ)
local notation "U" => ((multiplier d μ l t):ℝ) * n₁

set_option maxRecDepth 6000 in
theorem tariff_bound (s : 0 ≤ μ) (b : j ≤ l) (g f : ℕ) :
    Consumption.tariff d μ j (wide t) (high t) g f ≤
      U * (rootRate d μ t.rows g + r₁^(1/2+μ)*f) := by
  have n : (wide t:ℝ) ≤ Z*n₁ := (Nat.cast_le.mpr (wide_total t)).trans (bound_n t)
  have ca : beta (d+1)+μ ≤ E := Nat.le_ceil _
  have e {a : ℝ} (u : 0 ≤ a) (v : a ≤ E) :
      (high t:ℝ)^a ≤ Z ^ index d μ * r₁^a :=
    (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr (high_rank t)) u).trans
      (powered t u v le_rfl)
  have u := Cost.beta_gt (d+1)
  have x := mul_le_mul_of_nonneg_right
    (e (a:=beta (d+1)-1/2+μ) (by linarith only [s,u]) (by linarith only [ca]))
    (Real.sqrt_nonneg (g:ℝ))
  have y := mul_le_mul_of_nonneg_right
    (e (a:=1/2+μ) (by linarith only [s]) (by linarith only [ca,u]))
    (Nat.cast_nonneg (α:=ℝ) f)
  have z := mul_le_mul (mul_le_mul n (add_le_add x y) (by positivity) (by positivity))
    (factor_bound t b) (pow_nonneg (Nat.cast_nonneg _) _) (by positivity)
  unfold Consumption.tariff rootRate
  refine z.trans ?_
  rw [←dominant]
  have w := mul_le_mul_of_nonneg_left
    (one_le_mul_of_one_le_of_one_le (bound_z t) (bound_z t)) (show
    0 ≤ D * Z ^ index d μ * Z * n₁ *
      (r₁^(beta (d+1)-1/2+μ) * Real.sqrt g + r₁^(1/2+μ)*f) by positivity)
  linarith only [w]

structure Covers (F : Type) [Field F] [DecidableEq F] (C : Plan) (l : ℕ) : Prop where
  factor : ∀ t : Stage F, 4*(multiplier C.stage C.loss l t:ℝ)*t.pairs ≤ C.factor t

theorem plan (F : Type) [Field F] [DecidableEq F] (d : ℕ) (s : 0 ≤ μ) (l : ℕ) :
    ∃ C : Plan, C.stage = d ∧ C.loss = μ ∧ Covers F C l := by
  obtain ⟨r,b⟩ := degree (F:=F) d μ l
  refine ⟨⟨d,μ,s,r,0⟩,rfl,rfl,⟨fun t => ?_⟩⟩
  have h : 4*(multiplier d μ l t:ℝ) ≤ (logFactor (t.pairs+t.rows):ℝ)^r := by
    exact_mod_cast b t
  rw [Plan.factor]
  dsimp
  rw [Nat.cast_zero,zero_add,one_mul,mul_comm (t.pairs:ℝ)]
  exact mul_le_mul_of_nonneg_right h (by positivity)

namespace Covers
variable {C : Plan} (a : Covers F C l) (b : 0 ≤ δ) (e : δ ≤ C.loss)

include a b e

theorem low (x : j ≤ l) (o : 0 < g) :
    4*Epoch.rate δ j (size t) ≤ C.call t g := by
  refine (mul_le_mul_of_nonneg_left (rate t b e (d:=C.stage) x o) (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  rw [←mul_assoc,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (a.factor t) (Cost.rootRate_nonneg ..)

theorem full (x : j ≤ l) :
    4*Epoch.reserve δ j (size t) ≤ C.call t t.rows := by
  refine (mul_le_mul_of_nonneg_left (large t b e (d:=C.stage) x) (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  rw [←mul_assoc,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (a.factor t) (Cost.rootRate_nonneg ..)

theorem open_bound (x : j ≤ l) :
    4*Epoch.reserve δ j (size t) ≤ C.up t := by
  refine (full t a b e x).trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans (C.one t)))
  rw [rootRate,Real.sqrt_eq_rpow,← Real.rpow_add (zero_lt_one.trans_le (rbound t)),
    show beta (C.stage+1)-1/2+C.loss+1/2 = beta (C.stage+1)+C.loss by ring]
  exact le_mul_of_one_le_right (by positivity) (Nat.one_le_cast.mpr (logFactor_pos _))

theorem estimate (x : j ≤ l) (y : k ≤ l) (z : m ≤ l) (o : 0 < g) (f : ℕ) :
    Epoch.rate δ j (size t) +
      Consumption.tariff C.stage C.loss k (wide t) (high t) g f +
      allowance δ m t f ≤ C.call t g + C.flip t*f := by
  let A := (multiplier C.stage C.loss l t:ℝ) * n₁
  have i : 0 ≤ A := by unfold A; positivity
  have u := rate t b e (d:=C.stage) x o
  have v := tariff_bound t (d:=C.stage) C.loss_ge y g f
  have w := allowance_bound t b e (d:=C.stage) z o f
  have y₀ := mul_le_mul_of_nonneg_right (a.factor t)
    (show 0 ≤ rootRate C.stage C.loss t.rows g + r₁^(1/2+C.loss)*f from
      add_nonneg (Cost.rootRate_nonneg ..) (by positivity))
  have y₁ := mul_nonneg i (Cost.rootRate_nonneg C.stage C.loss t.rows g)
  have y₂ := mul_nonneg i (show 0 ≤ r₁^(1/2+C.loss)*f by positivity)
  unfold Plan.call Plan.flip
  unfold A at y₁ y₂
  linarith only [u,v,w,y₀,y₁,y₂]

end Covers

end Growth
end NR15.Root.High
