import NR15.Root.HiPort
import NR15.Root.HiBench
import NR15.Root.HiWaste

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 Finset
open scoped Classical

namespace Logbook
open NR53.Front NR53.Phys NR53.Branched NR53.Wedge NR53.Skew NR53.Skew.Hubs
open NR53.Branched.Rescan.Period NR53.Phys.Reader NR15.Flag.Aux
variable {F : Type} [Field F] [DecidableEq F] {n m r p r' p' : ℕ}
  {S : Selection r} {T : Selection r'} {a : Layout p S n} {a' : Layout p' T m}
  {C G : Matrix (Fin n) (Fin n) F} {B : Matrix (Fin m) (Fin m) F}
  {z₀ z₁ : Depot F} {x₀ x₁ : Tableau F} {v₀ v₁ : Addr} {mp : Courier.Mix F}
  {Z : Set (Fin n)}
open NR53.Phys.Bands

open NR15.Tier NR15.Tier.Market NR15.Flag.Ordered.Bottom.Pass.Harbor
open NR15.Flag.Aux.Epoch

set_option maxHeartbeats 1000000 in
theorem connect (d e : Market.Desk F) [NeZero d.n]
    (w : e.t.pairs = d.t.pairs) {G : Matrix (Fin d.n) (Fin d.n) F}
    (v : Relay d.n d.t.pairs (dep d) (dep e) d.x.1.2.2.1.2.1 e.x.1.2.2.1.2.1
        d.x.1.2.2.1.2.2 e.x.1.2.2.1.2.2 mp G) :
    ∃ a : Epoch.Change d e, a.log = log d.n ∧ a.flips = ∅ ∧ a.Valid ∧
      ∀ p b Z π, Printed b p a Z π →
        Shifted a Z π (Courier.amend d.n (dark d) mp (dep e).1.1.1.2.2.2 π) := by
  obtain ⟨σ,L,k⟩ := binds d.correct.names e.correct.names (clear d) e.q.filed.length w v
    (raw d) (raw e)
  exact ⟨⟨log d.n,σ,L,∅,(d.t.read d.x).live⟩,rfl,rfl,
    ⟨tied d,k.retained,fun i b _ => k.number i b,k.unit⟩,fun _ _ _ _ h => k.table _ _ h.stored h.support⟩

theorem dispose {d e : Market.Desk F} {a : Epoch.Change d e} {p : Size}
    {K : Grid F} {c : ℕ} (g : Point c p d K) (h : a.log = log d.n) :
    a.waste p ≤ 12*total p*Epoch.rank p := by
  unfold Epoch.Change.waste
  rw [h]
  exact waste g.dims g.width _

end Logbook
end NR15.Root.High
