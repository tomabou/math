import Rank2.OnlineInner.Center
import Rank2.Internal.Principal

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineInner
open Online Internal Internal.Cut Internal.Cut.Docket Polynomial
variable {m d k L c a b : ℕ} {A B : Wire}


def PrincipalRate (f : Family) (s : ℝ) :=
  ∃ (c : ℕ) (D : ℝ) (P : ℕ[X]), 0 < D ∧
    ∀ d m : ℕ, 5 ≤ m → c*width m ^ 2 ≤ d → ∃ w,
      PrincipalCorrect (f d m) w P ∧ (w:ℝ) ≤ D*(width m:ℝ)^s

noncomputable def primeFallback (T : OnlineWeight.Scheme) : Direct := fun d m =>
  if hn : 0 < m then
    if hd : 6 ≤ d then Principal.part hd (T.solve d ⟨0,hn⟩ true)
    else noWitness m
  else noWitness m

def fallbackRun (T : OnlineWeight.Scheme) :
    DirectRun (primeFallback T) permit 1024 := by
  intro d m
  unfold primeFallback
  exact (EC.branchD (fun hn => EC.branchD
    (fun hd => (openEC d m).seq (primeEC T true hd ⟨0,hn⟩))
    (fun _ => emptyEC m))
    (fun _ => emptyEC m)).up (by decide)

noncomputable def principal (S : Supply) (T : OnlineWeight.Scheme) : Family :=
  built S true (primeFallback T)

def principalRun (S : Supply) (T : OnlineWeight.Scheme) :
    Runs (principal S T) (permit+1024+2097152+1) (1024+24) := by
  have e := builtEC S true (Guard.wrap (primeFallback T)) (c:=permit) (a:=1024)
    (by rw [Guard.spec_wrap];exact fallbackRun T)
  rw [Guard.spec_wrap] at e
  exact e

theorem principalRate {ε : ℝ} (hε : 0 < ε) :
    ∃ S T, PrincipalRate (principal S T) (5/2+ε) := by
  obtain ⟨S,c,R,hR⟩ := supply hε
  obtain ⟨T,b,D,P,hD,hq⟩ := OnlineWeight.speed hε true
  obtain ⟨Q,hQ⟩ := Principal.bits P
  obtain ⟨J,hJ⟩ := Star.total_bits R Q
  let A := {a : ℕ × ℕ // (a.2:ℝ) ≤ D*(width a.1:ℝ)^(5/2+ε)}
  let m := fun a : A => a.val.1
  have hw : Growth m (5/2+ε) (fun a => a.val.2) := ⟨D,hD,fun a => a.property⟩
  have ht : Growth m (5/2+ε) (fun a => Principal.partW (m a) a.val.2) :=
    ((prep_growth m).lift (by linarith)).add (hw.add ((answer_growth m).lift (by linarith)))
  obtain ⟨B,hB,hb⟩ := ht
  obtain ⟨E,hE,he⟩ := budget_center true R hε hB
  refine ⟨S,T,c+b,E,J,hE,?_⟩
  intro d m hm hd
  rw [Nat.add_mul] at hd
  have ht : width m ≤ width m ^ 2 := by
    rw [sq]; exact Nat.le_mul_of_pos_left _ (by unfold width; omega)
  have hr := Nat.mul_le_mul_left c ht
  obtain ⟨t,hF,ht'⟩ := hR d m (by omega)
  obtain ⟨w,hq',hw⟩ := hq d m hm (by omega)
  have hn : 0 < m := by omega
  rw [principal,built,dite_eq_left hn,dite_eq_left (show 6 ≤ d from hF.grid),
    primeFallback,dite_eq_left hn,dite_eq_left (show 6 ≤ d from hF.grid)]
  exact ⟨_,Principal.reduce hF (Bridge.frames_pos m) ⟨0,hn⟩ hF.grid (hq' ⟨0,hn⟩) (Q := Q)
    (fun h => hQ h d m) (fun h => hJ m h d t),he ⟨m,t,Principal.partW m w,ht',hb ⟨(m,w),hw⟩⟩⟩

end Rank2.OnlineInner
