import Rank2.OnlineInner.Obstruct
import Rank2.OnlineInner.AtomRate

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineInner
open Online Internal Internal.Cut Internal.Sack Rotation Polynomial
variable {m d k L c a b : ℕ} {A B : Wire}


namespace Packets

noncomputable def solve (S : Cluster) (T : Supply) (F : OnlineExposure.Plan) :
    Secondary := fun d m hm hd =>
  Sack.finish hm hd ⟨0,by omega⟩ (S.lib d m) (focus S d hm)
    (T.kit d m (Bridge.frames m)) (F d m hm)

def solveRun (S : Cluster) (T : Supply) (F : Guard OnlineExposure.Plan)
    (e : OnlineExposure.Executes F.spec c a) :
    SecondaryRun (solve S T F.spec) (c+tariff) (a+1024) := by
  intro d m hm hd
  have hp : permit ≤ c+tariff := by unfold permit tariff;omega
  have hq : tariff ≤ c+tariff := by omega
  exact (((e d m hm).mono (Nat.le_add_right ..) le_rfl).keep
    (((evaluateEC T d m).mono hp le_rfl).keep
      ((freshEC S hm hd ⟨0,by omega⟩).mono hq le_rfl))).up (by omega)

theorem irregular {ε : ℝ} (he : Expose.Reveal) (hε : 0 < ε)
    {S : Cluster} (hp : PrincipalRate (principal S.vertex S.prime) (5/2+ε))
    (hf : FocusRate S (5/2+ε)) {F : OnlineExposure.Plan} (ht : OnlineExposure.Rated F ε) :
    ∃ T, Irregular (solve S T F) true (5/2+ε) := by
  obtain ⟨a,A,P,hA,ha⟩ := pool_rate hp (by linarith)
  obtain ⟨b,B,Q,hB,hb⟩ := hf
  obtain ⟨c,C,T,hC,hc⟩ := ht
  obtain ⟨V,k,R,hR⟩ := supply hε
  obtain ⟨J,hJ⟩ := finish_bits P Q T R
  let L := Sack.Bill R ε A B C
  let m := fun a : L => a.m
  have hw : Growth m (5/2+ε) (fun a => a.w) := ⟨A,hA,fun a => a.principal⟩
  have hj : Growth m (5/2+ε) (fun a => a.j) := ⟨B,hB,fun a => a.focused⟩
  have hi : Growth m (5/2+ε) (fun a => a.i) := ⟨C,hC,fun a => a.exposure⟩
  have hv := Star.allowed_costs (m := m) (R := R) (t := fun a => a.times) hε (fun a => a.ok)
  obtain ⟨D,hD,hd⟩ := finish_growth hε hv hw hj hi
  refine ⟨V,a+b+c+k,D,J,hD,?_⟩
  intro d m hm hd' ht
  rw [Nat.add_mul,Nat.add_mul,Nat.add_mul] at ht
  have hk : width m ≤ width m ^ 2 := by
    rw [sq]; exact Nat.le_mul_of_pos_left _ (by unfold width; omega)
  have hk' := Nat.mul_le_mul_left k hk
  obtain ⟨w,hq,hw⟩ := ha d m (by omega)
  obtain ⟨j,hU,hj⟩ := hb d m hm (by omega)
  obtain ⟨i,hf,hi⟩ := hc d m hm (by omega)
  obtain ⟨t,hE,ht'⟩ := hR d m (by omega)
  let o : Fin m := ⟨0,by omega⟩
  exact ⟨_,finish_ok (o := o) hm hd' rfl he hq hU hE hf (fun h => hJ m h d t),
    hd ⟨m,t,w,j,i,ht',hw,hj,hi⟩⟩

end Packets

end Rank2.OnlineInner
