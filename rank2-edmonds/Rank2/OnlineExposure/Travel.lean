import Rank2.OnlineExposure.Motion
import Rank2.OnlineExposure.Basin

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 180000
namespace Rank2.OnlineExposure
open Online Internal Internal.Cut Expose Expose.Play Expose.Device OnlineInner Audit Expose.Polys 
variable {m d k L c a b : ℕ} {A B : Wire}
variable {K I J : Type} {N n l i w j u : ℕ} {D : Wire}


namespace Program
variable [Field K] {g : Gauge K} {z : Fin d → K} {u₀ : Fin m → K} {D₀ : Book m k K}
  {G : Roads m} {S : Schedule m} {a₀ : Lanes.Data m} {M : Surface m K}
  {σ : Fin 6 → Fin m} {T : Finset (Fin 6)} {l₀ : Fin 6} {t : K}
  {E : Engine} {f : Gear d m k}
variable {hd : 6 ≤ d} {R : Request m} {P Q : Claim m} {go : Unit → Script d m k}

def sparse (k : ℕ) (hd : 6 ≤ d) (a : Lanes.Data m) (go : Unit → Script d m k) :
    Script d m k :=
  each k hd (fun i => (Lanes.read a i).view) go

theorem Cert.sparse (ha : Lanes.Covers a₀ G S)
    (hq : Cert f i w (withAll R S Tag.view) (go ())) :
    Cert f i (19*m*testFee k+w) R (Program.sparse k hd a₀ go) := by
  unfold Program.sparse Program.each
  refine Cert.series (σ:=fun i => (Lanes.read a₀ i).view) (go:=go) (hd:=hd)
    (hj:=le_refl (19*m)) hq ?_
  intro K _ M e h
  refine ⟨e,?_⟩
  intro p hp
  obtain ⟨i,rfl⟩ := ha p (Finset.mem_union_right _ hp)
  exact h i i.isLt

namespace Engine

/-- The continuation after the six updates is suspended inside the
negative branch. No continuation is built on an early exit. -/
def travel (E : Engine) (k : ℕ) (hk : 0 < k) (hd : 6 ≤ d) (hw : Enough d) (i : ℕ)
    (a : Lanes.Data m) (σ : Fin 6 → Fin m) (go : Unit → Script d m k) : Script d m k :=
  Cmd.attach (((alarmEC k σ hd).mono (show permit ≤ speed by decide) le_rfl).cond
    (fun _ => (leaveEC k σ hd).mono (by decide) le_rfl)
    (fun _ => ((E.motionEC k hk hw a σ (List.finRange 6) (6*i)).mono
      (by decide) le_rfl).seq (go ()).run))

theorem travel_code {hk : 0 < k} {hw : Enough d} :
    (E.travel k hk hd hw i a₀ σ go).code =
      Code.cond (alarm k σ hd) (leave k σ hd)
        ((E.motion k hk hw a₀ σ (List.finRange 6) (6*i)).seq (go ()).code) := by
  rw [travel,Cmd.code_attach]
  rfl

def move (E : Engine) (k : ℕ) (hk : 0 < k) (hd : 6 ≤ d) (hw : Enough d) :
    Travel d m k :=
  fun i a σ go => sparse k hd a (fun _ =>
    E.travel k hk hd hw i a σ (fun _ => sparse k hd a go))

end Engine

theorem Matches.travel (hE : Matches E f) (ha : Lanes.Covers a₀ G S) (hi : i < 2*m)
    (hk : Cert f (i+1) w (arrived G P S σ) (go ())) :
    Cert f i (testFee k+(movingW f i+w)) (withAll (need G P) S Tag.view)
      (E.travel k f.positive f.reserve f.wide i a₀ σ go) := by
  have ht : (List.finRange 6).toFinset = Finset.univ := by ext j;simp
  have hp : f.Paid G S σ (6*i) Finset.univ
      (E.motion k f.positive f.wide a₀ σ (List.finRange 6) (6*i)) := by
    rw [←ht]
    exact hE.motion ha σ (6*i) _ (List.nodup_finRange _) (by simp;omega)
  have e : 6*i+(Finset.univ : Finset (Fin 6)).card = 6*(i+1) := by simp;omega
  constructor
  intro K _ _ g h j z a C b u D hs hh
  rw [Engine.travel_code]
  refine (Yields.cond (alarm_ok hs.data σ f.reserve)
    (fun h₀ => (leave_ok hs.data hs.current h₀ f.reserve).weaken
      (show exitW m k ≤ movingW f i+w+Device.reserve m k by unfold Device.reserve;omega)
      (show exitH k (Book.factorH j) ≤ capH f j by unfold capH;dsimp only;omega))
    ?_).weaken ?_ ?_
  · intro h₀
    have hn : prior G P S σ K D.flat := ⟨hh,not_not.mp h₀⟩
    obtain ⟨u',D',hc,he,ht⟩ := hp hs (Advance.start hn.1.1.1 hn.2 S)
    rw [e] at he hc
    have hy := hk.run he ⟨_,hn,ht,ht.shift (front_inj hs.alphabet.1 f.wide)⟩
    exact (Yields.seq hc hy).weaken (by unfold movingW;omega)
      (max_le (le_max_left _ _) le_rfl)
  · unfold testFee;omega
  unfold capH;dsimp only;omega

theorem Matches.move (hE : Matches E f) :
    Travels f (E.move k f.positive f.reserve f.wide) := by
  intro G P Q S a σ i n go ha hi hb hk
  have hq : Cert f (i+1) (Device.bill f (i+1) n)
      (withAll (arrived G P S σ) S Tag.view) (go ()) := by
    apply Cert.infer hk
    intro K _ M e
    obtain ⟨⟨N,hn,hu,ht⟩,he⟩ := e
    have hz := hu.keeps.saved hn.1.1.1.active hu.safe.active hn.1.2 he
    exact ⟨hu.safe,hb hn.1.1.2 hz ht⟩
  unfold Engine.move
  have hx := Cert.sparse (go:=go) (hd:=f.reserve) ha hq
  have hy := hE.travel (go:=fun _ => sparse k f.reserve a go) ha hi hx
  refine Cert.pay (Cert.sparse (hd:=f.reserve)
    (go:=fun _ => E.travel k f.positive f.reserve f.wide i a σ (fun _ =>
      sparse k f.reserve a go)) ha hy) ?_
  have ht := Nat.mul_le_mul_right (testFee k) (show 19*m+1+19*m ≤ m*40 by omega)
  rw [Nat.add_mul,Nat.add_mul,one_mul,mul_assoc m 40] at ht
  have h₁ := f.elapsed_mono (show 6*i ≤ 6*(i+1) by omega)
  have h₂ := f.elapsed_mono (show 6*(i+1) ≤ 12*m by omega)
  unfold Device.bill movingW unitFee
  rw [Nat.add_mul,Nat.mul_add m]
  omega


end Program

end Rank2.OnlineExposure
