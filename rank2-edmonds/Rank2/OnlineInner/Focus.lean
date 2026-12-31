import Rank2.OnlineInner.Choice
import Rank2.OnlineInner.Sweep

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineInner
open Online Internal Internal.Cut Internal.Sack Internal.Sack.Spin Rank2.OnlineInner.Packets Polynomial
variable {m d k L c a b : ℕ} {A B : Wire}


namespace Rotation

noncomputable def focus (S : Cluster) (d : ℕ) (hm : 5 ≤ m) :
    Inspect (Focus d m) m :=
  if hd : 23 ≤ d then Spin.solve hd ⟨0,by omega⟩ (S.lib d m) (batch S d m)
  else noWitness m

def liveEC (S : Cluster) (hd : 23 ≤ d) (o : Fin m) :
    EC (Spin.solve hd o (S.lib d m) (batch S d m)) Packets.tariff 16384 := by
  have u : EC (aim hd o) Packets.tariff 256 := (aimEC hd o).mono (by decide) le_rfl
  have w : EC (Spin.sample (batch S d m)) Packets.tariff 32 :=
    (sampleEC S d m).mono (by decide) le_rfl
  emit_ec [u,w,@stageEC]

def focusEC (S : Cluster) (d : ℕ) (hm : 5 ≤ m) :
    EC (focus S d hm) Packets.tariff 32768 := by
  unfold focus
  exact (EC.branchD (fun hd => liveEC S hd (⟨0,by omega⟩ : Fin m))
    (fun _ => (emptyEC m).mono (by decide) le_rfl)).up (by decide)

def FocusRate (S : Cluster) (s : ℝ) :=
  ∃ (c : ℕ) (D : ℝ) (P : ℕ[X]), 0 < D ∧
    ∀ d m : ℕ, ∀ hm : 5 ≤ m, c*width m ^ 2 ≤ d → ∃ w,
      FocusCorrect (focus S d hm) w P ∧ (w:ℝ) ≤ D*(width m:ℝ)^s

theorem focused {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Cluster, PrincipalRate (principal S.vertex S.prime) (5/2+ε) ∧
      FocusRate S (5/2+ε) := by
  obtain ⟨R,T,hp⟩ := principalRate hε
  obtain ⟨a,A,P,hA,ha⟩ := pool_rate hp (by linarith)
  obtain ⟨k,hk⟩ := OnlineFast.radix_for (half_pos hε)
  obtain ⟨B,Q,hB,hb⟩ := OnlineFast.avoidance 48 hk
  obtain ⟨J,hJ⟩ := Spin.bits P Q
  let L := Spin.Bill ε A B
  let m := fun i : L => i.m
  have hw : Growth m (5/2+ε) (fun i => i.w) := ⟨A,hA,fun i => i.principal⟩
  have hj : Growth (fun i => amount (m i)) (1+ε/2) (fun i => i.j) := ⟨B,hB,fun i => i.draw⟩
  obtain ⟨D,hD,hd⟩ := solve_growth hε hw hj
  let S := Packets.Cluster.mk R T k hk.min
  refine ⟨S,hp,a+(2*k+Fast.allowance 48)*factor+23,D,J,hD,?_⟩
  intro d m hm hv
  obtain ⟨h₁,h₂,h₃⟩ := budget hv
  obtain ⟨w,hq,hw⟩ := ha d m h₁
  obtain ⟨j,hf,hj⟩ := hb d (amount m) h₂
  let o : Fin m := ⟨0,by omega⟩
  rw [focus,dite_eq_left h₃]
  refine ⟨Spin.solveW m w j,?_,hd ⟨m,w,j,hw,hj⟩⟩
  intro K _ _ g h z a C b hi n s r τ hr he
  exact (Spin.solve_ok hi h₃ (o := o) rfl hq hf s r τ hr he).weaken le_rfl (hJ m h d)

end Rotation

end Rank2.OnlineInner
