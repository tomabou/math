import Rank2.OnlineTower.Start
import Rank2.OnlineTower.Route
import Rank2.OnlineTower.Depth

/-! Uniform small-field completion at a given enumerated finite subfield.
The construction is independent of the compressed solver. It returns
the same rank and first support through successive scalar restriction. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineTower
open Online UniformDense
variable {K : Type} [Field K] {p e d m q w k : ℕ}

open OnlineExtension

theorem input_size (hp : p.Prime) (he : 0 < e) (hq : q = p^e) : 2 ≤ q := by
  rw [hq]
  exact hp.two_le.trans (Nat.le_self_pow (by omega) _)

def complete : OnlineExtension.Lift :=
  fun {K} _ _ d m p _e q hp hc he hq hd z hz f X =>
    letI : Finite K := Finite.of_surjective z.get hz.2
    let a := first hc he hq z hz
    let n := depth d
    let r := route d m p f n.val q hd.le (enough d (input_size hp he hq)) a.val z X
    ⟨r.val,a.work+n.work+r.work+64,max a.peak (max n.peak r.peak)⟩

theorem total {a b c : ℕ} (hd : q < d)
    (ha : a ≤ 80+128*q*limit q) (hb : b ≤ 80*limit d)
    (hc : c ≤ bound d m w (depth d).val) :
    a+b+c+64 ≤ 33554432*(d+m^2+w)*limit d^17 := by
  let N := d+m^2+w
  have hN : 1 ≤ N := by unfold N; omega
  have hl : 1 ≤ limit d := by unfold limit;omega
  have h₁ : limit d ≤ limit d^17 := Nat.le_self_pow (by decide) _
  have h₂ := Nat.mul_le_mul (show q ≤ N by unfold N;omega)
    ((limit_mono hd.le).trans h₁)
  have h₃ := h₁.trans (Nat.le_mul_of_pos_left _ hN)
  have h₄ := hl.trans h₃
  have h₅ := Nat.mul_le_mul (tariff_growth d)
    (show 64*(1+N) ≤ 128*N by omega)
  unfold bound at hc
  rw [add_assoc 1 d,add_assoc 1 (d+m^2)] at hc
  change c ≤ 131072^(depth d).val * (64*(1+N)) at hc
  change a+b+c+64 ≤ 33554432*N*limit d^17
  linarith only [ha,hb,hc,h₂,h₃,h₄,h₅]

theorem complete_ok : OnlineExtension.Tower complete 33554432 17 := by
  intro K _ _ d m p e q hp hc he hq hd z hz f full w peak hf B
  let _ : Finite K := Finite.of_surjective z.get hz.2
  have ha := first_cost hc he hq z hz
  have hn := depth_ok d
  have h := route_ok hf (depth d).val q hd.le (enough d (input_size hp he hq))
    (first hc he hq z hz).val z hz.1 B
  exact ⟨h.val,total hd ha.1 hn.work h.work,
    max_le (ha.2.le.trans (Nat.zero_le _)) (max_le (hn.peak.trans (Nat.zero_le _)) h.peak)⟩

end Rank2.OnlineTower

namespace Rank2.OnlineExtension

theorem towerReady : TowerReady :=
  ⟨OnlineTower.complete,33554432,17,OnlineTower.complete_ok⟩

end Rank2.OnlineExtension
