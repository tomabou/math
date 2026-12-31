import Rank2.OnlineExposure.Loop

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineExposure
open Online Internal Internal.Cut Expose Expose.Play Expose.Device OnlineInner
variable {m d k L c a b : ℕ} {A B : Wire}
variable {K I J : Type} {N n l i w j u : ℕ} {D : Wire}
variable {f : Gear d m k} {G : Roads m} {P Q : Claim m} {R : Request m}

namespace Program

section Many
variable [Fintype I] [DecidableEq I] [Address I] [Numbered I] [Listing I]

@[macro_inline] def survey (d k : ℕ) (τ : I → Tag m)
    (hi : 0 < Fintype.card I) (hf : Listing.fee I ≤ 8)
    (go : (I → Bool) → Script d m k) : Script d m k :=
  Cmd.hand (Reader.mask I hi)
    (EC.tab (fun i => queryEC d k (τ i)) (by unfold permit;omega))
    go (by decide) (by unfold OnlineExposure.reserve;omega)

theorem Cert.survey {τ : I → Tag m} {go : (I → Bool) → Script d m k}
    {hi : 0 < Fintype.card I} {hf : Listing.fee I ≤ 8}
    (hq : ∀ v, Cert f i w (withClaim R (allAnswers τ v)) (go v)) :
    Cert f i (Fintype.card I*unitFee k+w) R (Program.survey d k τ hi hf go) := by
  constructor
  intro K _ _ g h j z a C b u D e hh
  unfold Program.survey
  refine Yields.weaken (w := Fintype.card I*(queryW k+2) +
      ((Route.mask I).fee 0+(w+Device.reserve m k))) (h:=capH f j)
      (Cmd.hand_ok (P := fun v => allAnswers τ v K (normal D.flat)) _ _ ?_ ?_) ?_ le_rfl
  · have hv := fun i => query_ok e.data (τ i)
    unfold Tests at hv
    choose v hv ht using hv
    refine ⟨v,(Cost.table hv).weaken le_rfl ?_,ht⟩
    unfold capH;dsimp only;omega
  · intro v hv
    exact (hq v).run e ⟨hh,hv⟩
  · change _ + (Fintype.card I*3+_) ≤ _
    have hm : queryW k+2+3 ≤ unitFee k := by unfold unitFee askFee testFee;omega
    simpa only [Nat.mul_add,add_assoc] using Nat.add_le_add_right
      (Nat.mul_le_mul_left (Fintype.card I) hm) (w+Device.reserve m k)

theorem Wins.survey {τ : I → Tag m} {go : (I → Bool) → Script d m k}
    {hi : 0 < Fintype.card I} {hf : Listing.fee I ≤ 8}
    (hq : ∀ v, Wins f G i n (add P (allAnswers τ v)) (go v)) :
    Wins f G i (Fintype.card I+n) P (Program.survey d k τ hi hf go) := by
  unfold Wins
  rw [bill_add]
  apply Cert.survey
  exact fun v => Cert.infer (hq v) (fun e => ⟨e.1.1,e.1.2,e.2⟩)

end Many

def inspect (d k : ℕ) (hm : 0 < m) (τ : PairAt m → Tag m)
    (q : (PairAt m → Bool) → Script d m k) : Script d m k :=
  survey d k τ (by simpa [PairAt] using Nat.mul_pos hm hm)
    (by apply of_decide_eq_true;rfl) q

def scan (d k : ℕ) (hm : 0 < m) (τ : Fin m → Tag m)
    (q : (Fin m → Bool) → Script d m k) : Script d m k :=
  survey d k τ (by simpa using hm) (by apply of_decide_eq_true;rfl) q

variable {hm : 0 < m}

theorem Cert.inspect {τ : PairAt m → Tag m} {q : (PairAt m → Bool) → Script d m k}
    (hq : ∀ v, Cert f i w (withClaim R (allAnswers τ v)) (q v)) :
    Cert f i (m*m*unitFee k+w) R (Program.inspect d k hm τ q) := by
  rw [show m*m = Fintype.card (PairAt m) by simp [PairAt]]
  exact Cert.survey hq

theorem Wins.inspect {τ : PairAt m → Tag m} {q : (PairAt m → Bool) → Script d m k}
    (hq : ∀ v, Wins f G i n (add P (allAnswers τ v)) (q v)) :
    Wins f G i (m*m+n) P (Program.inspect d k hm τ q) := by
  rw [show m*m = Fintype.card (PairAt m) by simp [PairAt]]
  exact Wins.survey hq

theorem Wins.scan {τ : Fin m → Tag m} {q : (Fin m → Bool) → Script d m k}
    (hq : ∀ v, Wins f G i n (add P (allAnswers τ v)) (q v)) :
    Wins f G i (m+n) P (Program.scan d k hm τ q) := by
  unfold Program.scan
  simpa only [Fintype.card_fin] using (Wins.survey (τ:=τ) (go:=q)
    (hi:=by simpa using hm) (hf:=by apply of_decide_eq_true;rfl) hq)


end Program

end Rank2.OnlineExposure
