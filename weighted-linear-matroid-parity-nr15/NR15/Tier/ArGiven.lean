import NR15.Tier.ArTrip
import NR15.Regrade.Witness
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Regrade

open NR53 NR53.Front NR53.Phys NR53.Phys.Reader NR53.Repair NR53.Repair.Actual
open NR53.Repair.Actual.Forest NR53.Repair.Actual.Middle NR53.Branched
open NR53.Branched.Rescan.Renew
open NR53.Wedge NR53.Wedge.Spin NR53.Phase NR53.Substitute.Pool
open NR15.Slope NR15.Meter NR15.Descent Finset
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n r p h d o k j₀ t b H N R W : ℕ}
  {A : Mat F r p} {c w : Fin p → ℤ} {J : Selection p} {S : Selection r} {L : Prices r h}
  {τ ν : Reprice.Task (Ordinary.Name p S) n} {a : Layout p S n}
  {v : Addr} {l : Ordinary.Answer} {z : Cabinet F} {x : Tableau F}
  {old newer m : Mem Bool} {labels : Mem ℕ} {y : Panel F} {u : Bank.Old F n}
  {K C D G : Matrix (Fin n) (Fin n) F} {M B : (Fin n → F) →ₗ[F] (Fin n → F)}
  {i j : Fin n} {P : Mouth.Scale} {s : Raise.Batch F} {X : Meter.Source F n}
variable [NeZero n]
variable {out : Raise.Done F} {z' : Cabinet F} {u' : Bank.Old F n}
  {α : Spin.Structure (Fin n)} {q : Fin n → ℤ}
  {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {ν₀ : Reprice.Task (Ordinary.Name p S) n}
  {V : Grid F}
open NR53.Phys.Uncut NR53.Phys.Uncut.Timeline.Track
variable {solver : Sparse.Input F → Sparse.Stage F}
open NR15.Shoal
variable {T cap e f : ℕ} {b₁ b₀ : Bank.New F n}
  {book : Mem Chain.Strip} {Z₀ Z₁ : Chain.Desk F} {δ μ : ℝ}
set_option quotPrecheck false

variable (v₀ : Trip τ A c L l v d old newer labels z x K M P R W H m solver y u book k t B ν G D)
local notation "X₀" => source τ z x old newer P R
local notation "s₀" => batch n d p H v old newer (Shoal.floor d y) x
local notation "out₀" => ((s₀).changes solver)
local notation "g₀" => destination ν s₀ out₀
local notation "init₀" => Descent.initial X₀ K
local notation "low₀" => bottom solver u D (Shoal.floor d y) x s₀ labels

open NR53.Branched.Refill
local notation "µ₀" => hits (Branched.layout τ) old newer
local notation "Q₀" => 56 * ((chosen p old ∆ chosen p newer).card) + 8

include v₀ in
theorem Trip.new_tint (iss : Issuer F) (h : HotSolves solver) :
    shades n (out₀).1 = Branched.signs (rowBits n d) := by
  obtain ⟨_,_,e⟩ := v₀.job.ready
  obtain ⟨α,q,A₀,B₀,g,r⟩ := v₀.floor.lower.low.board
  obtain ⟨_,_,_,_,_,_,_,a⟩ :=
    g.hot_renewed e.observe v₀.floor.lower.low.small iss h
  have e₀ := r.tint a
  have e₁ : shade n (Shoal.floor d y) = rowBits n d := by rw [row_bits];rfl
  exact congrArg Branched.signs (e₀.trans e₁)

set_option maxHeartbeats 1200000 in
include v₀ in
theorem Trip.new_given (iss : Issuer F) (h : HotSolves solver)
    {C : ℕ} (a : 10*n ≤ N) (b : 0 < C) (c₀ : 6*H ≤ C) (g : 6*d ≤ C*C) :
    Hull.Given n d N C Q₀ (out₀).2.1 (out₀).2.2.1 (out₀).2.2.2 (µ₀) m := by
  obtain ⟨_,_,e⟩ := v₀.job.ready
  have r := e.bound
  have u : (out₀).2.2.1.1 ≤ 6*d := v₀.floor.duty.pages
  refine ⟨⟨b,r,by omega,u.trans g,by omega,u.trans (by omega),
    v₀.floor.duty.count.trans a⟩,v₀.new_sound iss h,v₀.shown.marks,
    (v₀.new_depth iss h).mono c₀,?_⟩
  obtain ⟨α,q,P,B,X,w,l,_,t,p⟩ := (v₀.witness iss h).overlap
  refine ⟨α,_,q,_,P,B,X,w,l,fun i _ => congrFun (v₀.new_tint iss h) i,
    fun i y => t.mem_iff.mpr y,?_⟩
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using p

end NR15.Regrade
