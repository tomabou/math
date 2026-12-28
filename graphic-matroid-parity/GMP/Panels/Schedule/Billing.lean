import GMP.Panels.Schedule.Priced
import GMP.Panels.Schedule.Shelf
import GMP.Panels.Schedule.Pay
import GMP.Panels.Schedule.Run

/-!
# From local prices to a checked table procedure

The setup and each successful day use the same mutable service
state. Charge setup once, propagate the residual credit through
the realized moves, and apply the cap at the actual odd distance.
-/

namespace GMP.Panels.Shelf

open GMP.Cost GMP.Search GMP.Graphic GMP.Search.Ordered.Input GMP.Driver UMP.HI
open GMP.Reduction.ArrayCode GMP.Outer

variable {n m k c d : ℕ} {K C : ℝ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}

/-- Five local bounds needed by the day counter. Base cost includes the
registration credit exactly once. -/
structure Invoice (n m k c : ℕ) (K : ℝ) (p e g f t : ℕ) : Prop where
  base : (p:ℝ) ≤ K*Outer.rate n m c (2*k+1)
  move : (g:ℝ) ≤ K*Budget.motion n (2*k+1) c
  entry : (e:ℝ) ≤ K*Budget.scalar n (2*k+1) c
  tariff : (f:ℝ) ≤ K*Budget.scalar n (2*k+1) c*Budget.spread n (2*k+1)
  price : (t:ℝ) ≤ K*Budget.scalar n (2*k+1) c*Budget.spread n (2*k+1)

private theorem motion_nn (n ℓ c : ℕ) : 0 ≤ Budget.motion n ℓ c := by
  unfold Budget.motion Budget.hMove Budget.jMove Budget.qMove Time.scale Time.W
  split_ifs <;> positivity

variable {p q e g f u : ℕ}

theorem Invoice.increase (z : Invoice n m k c K p e g f u)
    (le : q ≤ d*(m*Time.width n)+p) : Invoice n m k c (d+K) q e g f u := by
  have ad : K ≤ d+K := le_add_of_nonneg_left (by positivity)
  have sc := mul_le_mul_of_nonneg_right ad (Budget.scalar_nonneg n (2*k+1) c)
  have sp := mul_le_mul_of_nonneg_right sc
    (Nat.cast_nonneg (Budget.spread n (2*k+1)))
  refine ⟨?_,z.move.trans (mul_le_mul_of_nonneg_right ad (motion_nn _ _ _)),
    z.entry.trans sc,z.tariff.trans sp,z.price.trans sp⟩
  rw [add_mul]
  refine (Nat.cast_le.mpr le).trans ?_
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (Budget.width_rate n m c (2*k+1))
    (by positivity)) z.base

def Mode.thick : Mode → Bool
  | .short | .pair => false
  | _ => true

theorem Mode.thickness {v : Mode} {ℓ : ℕ} (hn : 0 < n) (r : v.Range n ℓ) :
    epsilon (Capped.params n ℓ) = v.thick := by
  cases v with
  | short => exact eps_short r
  | pair => exact eps_pair r.1 r.2
  | third => exact eps_late hn r.1
  | plain | packed =>
    exact eps_late hn ((Time.scale_mono hn (by norm_num [Time.cutoff] :
      (3:ℝ)/13 ≤ Time.cutoff)).trans_lt r.1)
end GMP.Panels.Shelf

namespace GMP.Panels.Shelf

open GMP.Cost GMP.Search GMP.Graphic GMP.Search.Ordered.Input GMP.Driver UMP.HI
open GMP.Reduction.ArrayCode GMP.Outer

variable {n m k c d : ℕ} {K C : ℝ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}

variable {h : FrozenChart G s t k a} {S : Type} {D : Dispatch.Service S}
  {v : Mode} {ε : Bool} {p : Stack.Trial (Commit.Aux × S)}
  {setup : Code (GMP.Input × Kernel.Pre) S}

/-- Either kind of trial, with the actual service supplied by the client. -/
def Equipped (N : h.Numeric ε D) (p : Stack.Trial (Commit.Aux × S)) : Prop :=
  (p = Commit.ordinaryTrial D N.entry ∧ N.Full) ∨
  ∃ H, p = Commit.shortTrial D N.entry H ∧ N.Brief H

theorem Equipped.correct {N : h.Numeric ε D} (support : Equipped N p)
    (sh : Budget.Shape n m k) (hs : Lower G.matrix s (Driver.dist k))
    (w : S) (hw : N.base.valid (h.atStart ε) w) (cap : ℕ)
    (cover : cap ≤ Capped.cap n k) :
    N.ValidOutput cap w (Kernel.run p (h.scanInput ε cap w)) := by
  have small : k ≤ n + 1 := by
    have := sh.short.trans (Nat.sqrt_le_self n)
    omega
  rcases support with ⟨rfl,full⟩|⟨H,rfl,brief⟩
  · exact N.ordinary full small hs w hw cap cover
  · exact N.short brief small hs w hw cap cover

def Charged (v : Mode) (D : Dispatch.Service S)
    (setup : Code (GMP.Input × Kernel.Pre) S) (p : Stack.Trial (Commit.Aux × S))
    (c : ℕ) (K : ℝ) : Prop :=
  ∀ {n m k : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
      {t : State (Node n m) Bit} {a : Frozen.Archive},
    Budget.Shape n m k → 0 < k → Lower G.matrix s (Driver.dist k) →
    v.Range n (Driver.dist k) → ∀ h : FrozenChart G s t k a,
    Change.Lineage G.matrix s t h.code → Routes.Named a.paths t →
    ∀ L, GMP.Trail.Valid h L →
    let z := setup.run (GMP.encode G,h.pre v.thick (policy n k) L)
    ∃ N : h.Numeric v.thick D, Equipped N p ∧ N.base.valid (h.atStart v.thick) z.1 ∧
      Invoice n m k c K (z.2 + N.base.credit (h.atStart v.thick) z.1)
        N.entryPrice N.movePrice N.tariff N.base.price

theorem allowance_cost {e a₁ a₂ : ℕ} (sh : Budget.Shape n m k)
    (paid : e ≤ FrozenChart.funds d n m + a₁+a₂+2)
    (fee : ((a₁+a₂:ℕ):ℝ) ≤ K*Outer.rate n m c (2*k+1)) :
    (e:ℝ) ≤ (242*d + K + 2)*Outer.rate n m c (2*k+1) := by
  have upper : e ≤ 242*d*(m*Time.width n)+(a₁+a₂)+2 := by
    rw [← Nat.add_assoc]
    exact paid.trans (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_right (sh.prepare d) a₁) a₂) 2)
  refine (Nat.cast_le.mpr upper).trans ?_
  rw [add_mul,add_mul,Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,
    Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left
    (Budget.width_rate n m c (2*k+1)) (by positivity)) fee)
    (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (Outer.one_rate sh.vertices sh.pairs c (2*k+1)) (by norm_num : (0:ℝ) ≤ 2))
end GMP.Panels.Shelf

namespace GMP.Panels.Shelf

open GMP.Cost GMP.Search GMP.Graphic GMP.Search.Ordered.Input GMP.Driver UMP.HI
open GMP.Reduction.ArrayCode GMP.Outer

variable {n m k c d : ℕ} {K C : ℝ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}

variable {S : Type} {D : Dispatch.Service S}
  {v : Mode} {p : Stack.Trial (Commit.Aux × S)}
  {setup : Code (GMP.Input × Kernel.Pre) S}

attribute [local irreducible] Capped.params Capped.cap policy epsilon
theorem Charged.client (nn : 0 ≤ K) (billed : Charged v D setup p c K) :
    Conditional v := by
  obtain ⟨d,prep⟩ := FrozenChart.allowance_exists
  obtain ⟨C,major,mc⟩ := Budget.motion_rate c
  have C₀ := zero_le_one.trans major
  refine ⟨Kernel.compile setup p,c,242*d+(100000+901*((1+C)*K))+2,
    by positivity,?_⟩
  intro n m k G s t a sh pos hs r h line named
  obtain ⟨L,ok,first,paid⟩ := prep h line v.thick (policy n k) (policy_length n k)
  obtain ⟨N,support,valid,u⟩ := billed sh pos hs r h line named L ok
  obtain ⟨o,law,result,price⟩ := h.compile_at first paid N
    (p₀:=p) (r:=policy n k) (ε:=v.thick) (b₀:=setup) (u:=GMP.encode G) rfl
    (support.correct sh hs _ valid (policy n k).2.1 (policy_cap n k).le)
  have fees := sh.priced major mc nn u.base u.move u.entry u.tariff u.price
  rw [show (policy n k).2.1 = Capped.cap n k from policy_cap n k] at law price
  have bound := allowance_cost sh price fees
  have same : epsilon (policy n k) = v.thick := by
    unfold policy
    exact Mode.thickness sh.vertices r
  unfold Works argument
  dsimp only
  rw [same]
  refine ⟨o,?_,result,bound⟩
  have basic : (if epsilon (policy n k) then 1 else Driver.dist k) =
      Policy.factor n (Driver.dist k) := by
    unfold policy
    exact correct_flag sh.vertices _
  rw [same] at basic
  unfold Policy.K Function.comp
  rw [← basic]
  exact law
end GMP.Panels.Shelf
