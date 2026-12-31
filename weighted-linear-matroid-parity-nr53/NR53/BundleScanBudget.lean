import NR53.BundleScanLimits
import NR53.BundleWalkerArithmetic
import NR53.BundleRestEnd
import NR53.BundleScanTrace

/-! Debt for selected ranks across a scan uses its own final postings and reservations, with no second history. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look.ScanEnv
open Finset Reserve Alarm OrderTree Reserve.Splice Reserve.Bundle Reserve.Head
open Skew Skew.Hubs Wedge Skew.Hubs.Delayed Scope
open Stages Phys Phys.Bands Activity Pilot
variable {F X : Type} [Field F] [DecidableEq F] {n : ℕ} {U H : Type} [Fintype U]
  {D : Family F (Fin n) U} {R : Hubs D H} {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
  {w : Look R x P} {c : w.ScanEnv} {u v z : c.Place} {i : Fin n} {K C k t τ b e l j r m : ℕ}
variable {α κ α' : ℕ} {g : OrderTree.Log.Book}
open Reserve.Panel
variable {s : Pause F} {d₀ : Delayed.Desk F w.peel.Tops (Fin n)} {T : Finset ℕ}
  {q : Reserve.Index} {a : c.Place} {t₄ e₄ j₄ m₄ : ℕ}

section
variable (y : Look w.peel.hubs (hopBack x) w.peel.parts)

theorem Scanned.gates (p : Scanned u s d₀ T t e j m l) :
    l + y.gateFund (w.nextOrder y d₀) ≤ w.gateFund c.ρ + (2*c.events.1 + 42*ratePairs n x) := by
  obtain ⟨z,_,_,_,_,_,_,trip,endAt,_⟩ := p.history
  obtain ⟨k,h⟩ := endAt.whole
  have o := (trip.distinct y h endAt.index).trans (card_le_card (filter_subset ..))
  have a := w.obstacles_le (y:=y) (ρ:=c.ρ) (Z₀:=c.Z) (v₀:=d₀) (Q:=s.1.2.1)
  have b₀ := w.busy_budget y c.ranked c.schedule c.inj h
  have v := Reserve.volume_le ((Reserve.seed_more ..).trans endAt.lists) (univ : Finset (Fin n))
  rw [w.ordered_trials] at v
  have m := (w.attention_le s.1.2.1).trans (Nat.add_le_add_left v _)
  have u₀ := w.rank_debit c.ranked c.schedule y h
  have q := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (w.edits_debit y d₀.L)
  have l₀ := w.pay_roots y
  have r := w.scan_payment c.ranked c.schedule y h
  unfold gateFund
  omega

end

/-! Explicit coefficients for the common potential of the sparse loop. No dependence on a traversal of all ranks. -/
def unitBudget (β d R : ℕ) := (β+1)^2 * (3871*d + 42690*R + 137)

def funds (β cold light gate tests : ℕ) :=
  2*coldFee β cold + (β+1)^2 * (272*light+892*gate+4*tests)

theorem lift_charges (β d R e j l m B : ℕ) :
    2*scanCharge β d R e j + 24*(m+l)*(β+1)+8+lastAllotment d B β ≤
      (β+1)^2*(2*(270*R+20*d+62*e)+4*j+24*(m+l)+8+5*(d+B+1)) := by
  let f := 4*j+24*(m+l)+5*(d+B+1)
  have h₁ : β+1 ≤ (β+1)^2 := by rw [pow_two];exact Nat.le_mul_of_pos_right _ (by omega)
  have a := Nat.mul_le_mul_left f h₁
  have b := Nat.mul_le_mul_left 8 (show 1 ≤ (β+1)^2 by omega)
  unfold f at a
  unfold scanCharge lastAllotment
  nlinarith only [a,b]

theorem pay_all {β d R B a b L L' G G' J J' : ℕ}
    (entries : e ≤ 2*m+7*l + (4*d+4*B+1)) (budget : B ≤ 2*d+6*R)
    (g : l+G' ≤ G+(2*d+42*R)) (y : m+L' ≤ L+(2*d+6*R)) (z : j+J' ≤ J+12*R)
    (h : t+2*coldFee β b ≤ 2*(coldFee β a+scanCharge β d R e j)) :
    allowance β t m l + 8 + lastAllotment d B β + funds β b L' G' J' ≤
      funds β a L G J + unitBudget β d R := by
  have p : 2*(270*R+20*d+62*e)+4*j+24*(m+l)+8+5*(d+B+1)+(272*L'+892*G'+4*J') ≤
      (272*L+892*G+4*J)+(3871*d+42690*R+137) := by omega
  have q := Nat.mul_le_mul_left ((β+1)^2) p
  rw [Nat.mul_add _ _ (272*L'+892*G'+4*J'),Nat.mul_add _ _ (3871*d+42690*R+137)] at q
  have a₀ := lift_charges β d R e j l m B
  unfold funds unitBudget allowance
  omega

/-! Concatenate the measured times while carrying the postprocessing credit and paying for the final projection. -/
theorem combined_time {p q K₁ K₂ k r : ℕ}
    (h : 0 < K₁) (f : 0 < K₂)
    (a : p + K₁*z.reserve ≤ K₁*((allowance c.β t m l+5)*c.speed + u.reserve))
    (b : q + K₂*prepay c.height T ≤ K₂*(c.exitFee d₀ t₄*c.rate + z.treeCost))
    (v : r ≤ q+k) :
    p+r+(K₁+K₂+k)*prepay c.height T ≤
      (K₁+K₂+k)*(c.billSize d₀ (t+t₄) m l * c.speed + u.reserve) := by
  let C := K₁+K₂+k
  have a₀ := Bundle.rescale h a (show K₁ ≤ C by unfold C;omega)
  have b₀ := Bundle.rescale f b (show K₂ ≤ C by unfold C;omega)
  have v₀ : r + C*prepay c.height T ≤ C*((c.exitFee d₀ t₄+1)*c.speed+z.reserve) := by
    have t₀ : c.exitFee d₀ t₄*c.rate + z.treeCost + 1 ≤
        (c.exitFee d₀ t₄+1)*c.speed+z.reserve := by
      have y := Nat.mul_le_mul_left (c.exitFee d₀ t₄) (show c.rate ≤ c.speed from Nat.le_add_right ..)
      have := c.speed_pos
      unfold Place.reserve
      rw [Nat.add_mul _ 1,Nat.one_mul];omega
    apply le_trans _ (Nat.mul_le_mul_left C t₀)
    rw [Nat.mul_add C _ 1,Nat.mul_one]
    have : k ≤ C := Nat.le_add_left ..
    omega
  have z₀ := Driver.loop_step a₀ v₀
  rw [← Nat.add_mul,show (allowance c.β t m l+5)+(c.exitFee d₀ t₄+1) =
    c.billSize d₀ (t+t₄) m l by unfold allowance exitFee billSize;unfold allowance;omega] at z₀
  exact z₀

/-! Uniform deterministic code for the whole rank scan on any validated initial checkpoint. -/
theorem rank_scan (F : Type) [Field F] [DecidableEq F] :
    ∃ (p : Code F (Walker F) (Pause F)) (C : ℕ), 0 < C ∧
    ∀ {n : ℕ} {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
      {x : Cabinet F} {P : H → FamilyOut F (Fin n)} {w : Look R x P}
      {c : w.ScanEnv} (u : c.Place), u.N = 0 →
      let y := p.run (u.walk 0)
      ∃ v T t e j m l, Scanned u y.1 v T t e j m l ∧
        y.2 + C*prepay c.height T ≤ C*(c.billSize v t m l * c.speed + u.reserve) := by
  obtain ⟨d⟩ := driver F
  obtain ⟨p,C,K,pos,e⟩ := exiting F
  refine ⟨d.throughRanks.seq p,d.scale+C+K,by omega,?_⟩
  intro n U H _ D R x P w c u h
  obtain ⟨z,t,l,j,m,r,trip,eq,time⟩ := d.main u h
  obtain ⟨v,T,t',l',j',a,done,le,price⟩ := e z trip.finish
  dsimp only [Code.run]
  rw [eq]
  exact ⟨v,T,t+t',l+l',j+j',m,r,⟨⟨_,_,_,_,_,_,_,trip,done,rfl,rfl,rfl⟩⟩,
    combined_time d.pos pos time price le⟩

/-! Combine the actual ledger with the four potentials of the input and output orders. -/
section

def fund (w : Look R x P) (β : ℕ) (ρ : Fin n → ℕ) :=
  funds β w.coolAxes.card w.lightFund (w.gateFund ρ) (w.testFund ρ)

theorem at_zero (p : w.Stops c.ρ c.Z 0 d₀ b) :
    d₀ = Delayed.Desk.init w.afterHubs := by
  cases p
  rfl

variable (y : Look w.peel.hubs (hopBack x) w.peel.parts)

theorem Scanned.credit (p : Scanned u s d₀ T t e j m l) (h : u.N = 0) (idle : u.s.2 = emptySides) :
    c.billSize d₀ t m l + fund y c.β (w.nextOrder y d₀) ≤
      fund w c.β c.ρ + unitBudget c.β c.events.1 (ratePairs n x) := by
  obtain ⟨v,b,k,whole⟩ := p.complete.1
  have st := u.rest.stop
  rw [h] at st
  have z := p.amort
  rw [h,at_zero st] at z
  exact pay_all p.entries (p.fans y) (p.gates y) (p.sublist y) (p.checks y)
    (w.amortized_scan y c.ranked c.schedule whole p.complete.2.2.2 idle z)

end

end NR53.Front.Look.ScanEnv
