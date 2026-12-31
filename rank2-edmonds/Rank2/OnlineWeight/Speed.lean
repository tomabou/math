import Rank2.OnlineWeight.Costs

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineWeight
open Online Internal _root_.Rank2.Prime
open _root_.Rank2.Prime.Provision
variable {d m : ℕ} {A B : Wire}


open Polynomial
variable {ε s D : ℝ} {need : Bool}

def Ready (S : Scheme) (need : Bool) (c : ℕ) (D : ℝ) (P : ℕ[X]) (s : ℝ) :=
  ∀ d m : ℕ, 5 ≤ m → c*width m ^ 2 ≤ d → ∃ w,
    (∀ o : Fin m, Cut.PrimeCorrect need (S.solve d o need) w P) ∧
    (w:ℝ) ≤ D*(width m:ℝ)^s

theorem active (E : Supply d m) : ActionSpec need 10507 E (Scan.active need E) := by
  intro K _ _ g h z W p q σ τ μ T ha hr hw hg hp ho hb
  exact Scan.active_ok Naji.homogeneous Naji.circle ha hr hw hg hp ho hb

theorem speed (hε : 0 < ε) (need : Bool) :
    ∃ S c D P, 0 < D ∧ Ready S need c D P (Star.exponent need ε) := by
  obtain ⟨b,k,A,P,hk,hA,fa⟩ := OnlineBool.library_speed hε
  obtain ⟨B,Q,hB,fb⟩ := weightBound hε need hA fa
  obtain ⟨g,hg,C,R,hC,fc⟩ := guardBound
  let n := 1+(1+(1003+10507))
  obtain ⟨D,hD,hb⟩ := totals need hε hA hB hC n
  obtain ⟨J,hJ⟩ := Provision.bits P Q R n
  let S := Scheme.mk b k g hk hg
  refine ⟨S,2*k+guardSize g+3,D,J,hD,?_⟩
  intro d m hm hd
  have ht : 2*k+guardSize g+3 ≤ d :=
    (Nat.le_mul_of_pos_right _ (show 0 < width m ^ 2 by unfold width; positivity)).trans hd
  rw [Nat.add_mul,Nat.add_mul] at hd
  obtain ⟨u,hL,hu⟩ := fa d m (by omega)
  obtain ⟨v,hq,hv⟩ := fb d m (by omega)
  obtain ⟨w,hr,hw⟩ := fc d m (by omega)
  refine ⟨n*Provision.rate m u v w,?_,hb ⟨m,u,v,w,hu,hv,hw⟩⟩
  intro o K _ _ G h z X Y Z hi hx hn
  have ha := allowed (need:=need) (v:=v) (Q:=Q) (S.input d o) hm (by omega) hL
    (fun h => hq h o) hr
  have ht := Outer.enter_ok (active (S.input d o)) ha hi hx hn
  exact Yields.weaken ht le_rfl (hJ d m h u v w)

end Rank2.OnlineWeight

