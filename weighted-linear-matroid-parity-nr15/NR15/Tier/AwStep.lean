import NR15.Tier.AwTicket
import NR15.Tier.ArFinal
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Transmit
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open NR53.Phys NR53.Phys.Reader NR53.Front
open Matrix Finset NR15.Log NR15.Ruler NR53.Phys.Uncut
open NR53.Branched NR53.Branched.Rescan.Renew NR53.Branched.Rescan.Renew.Raise
open NR53.Phys.Uncut.Timeline.Track NR53.Repair.Actual.Middle NR53.Repair.Actual.Middle.Transit
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*}
  {T : ι → ℝ} {δ : ℝ}
  {domain : Review.Data F → Prop} {fees : Review.Data F → ℕ → ℝ}
  {a : ι → Batch F} {solver : Sparse.Input F → Sparse.Stage F}
  {m : Mem Bool} {C N W j k R : ℕ} {s : Batch F}
  {z : Cabinet F} {x : Tableau F} {V : Grid F}
  {u₀ : ι → Grid F × Grid F} {v₀ : ι → Grid F}
  {k₀ w₀ n₀ j₀ c₀ r₀ : ι → ℕ} {m₀ : ι → Mem Bool}
  {z₀ : ι → Cabinet F} {x₀ : ι → Tableau F}


/-- The physical output of the local pass. The two tabular views start
after the old marked instructions. The probes start before them. -/
def whole (solver : Sparse.Input F → Sparse.Stage F) (s : Batch F)
    (m : Mem Bool) (C : ℕ) (z : Cabinet F) (x : Tableau F)
    (U : Grid F × Grid F) (R : ℕ) (V : Grid F) :=
  let O := s.changes solver
  (O, Hull.response s.width s.rows C O.2.1 O.2.2.1 O.2.2.2 m false (move solver s U),
   send solver s (incoming s.width z x) R V)

end NR15.Transmit
end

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

open NR15.Reel
local notation "µ₀" => hits (Branched.layout τ) old newer
local notation "z₇" => Shoal.floor d y
local notation "W₁" => Shoal.charged (prior n (Shoal.floor d y) x).2 (hits (Branched.layout τ) old newer)
set_option maxHeartbeats 1800000 in
include v₀ in
theorem Trip.windowed (iss : Issuer F) (h : HotSolves solver)
    (al : Alike (prior n z₇ x).2 (s₀).tape (µ₀))
    {C : ℕ} (b : 0 < C) (c₀ : 6*H ≤ C) (g : 6*d ≤ C*C)
    {U : Grid F × Grid F} (e : Handoff.Twin d n (transport (W₁) u.matrix) U)
    (r : Mouth.Lists V n R u.rows) :
    let res := Transmit.whole solver s₀ m C z₇ x U R V
    Handoff.Twin d n (transport D u.matrix) res.2.1 ∧
    Mouth.Lists res.2.2 n R (Bank.Signals D u.rows) := by
  obtain ⟨D₀,o,_,_,_,f⟩ := v₀.center iss h al
  have v := (v₀.new_given iss h le_rfl b c₀ g).apply false (f _ _ e)
  rw [transport_comp,transport_comp] at v
  refine ⟨?_,v₀.send iss h al r⟩
  rw [o]
  exact v

end NR15.Regrade
