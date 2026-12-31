import Rank2.OnlineExposure.Pick
import Rank2.OnlineExposure.GraphLaw

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineExposure
open Online Internal Internal.Cut Expose Expose.Play Expose.Device 
variable {m d k L c a b : ℕ} {A B : Wire}
variable {K I J : Type} {N n l i w j u : ℕ} {D : Wire}


namespace Program

abbrev Script (d m k : ℕ) := Cmd (Desk d m k) (Emergence m)

structure Cert (f : Gear d m k) (i w : ℕ) (A : Request m) (q : Script d m k) : Prop where
  run : ∀ {K : Type} [Field K] [DecidableEq K] {g : Gauge K} {h j : ℕ}
    {z : Fin d → K} {a : Left m K} {C : Mid m K} {b : Right m K}
    {u : Fin m → K} {D : Book m k K},
    Device.State g h j z a C b (6*i) u D → A K D.flat →
    Yields g q.code (entry z u D) (Exposure a C b) (w+Device.reserve m k) (capH f j)

def Wins (f : Gear d m k) (G : Roads m) (i n : ℕ) (P : Claim m) (q : Script d m k) :=
  Cert f i (bill f i n) (need G P) q

variable {f : Gear d m k} {G : Roads m} {P Q : Claim m} {J R : Request m} {q : Script d m k}

theorem Cert.reduce (hq : Cert f i w J q) (le : w ≤ l) (hh : before R J) :
    Cert f i l R q :=
  ⟨fun e h => (hq.run e (hh h)).weaken (Nat.add_le_add_right le _) le_rfl⟩

theorem Cert.infer (hq : Cert f i w J q) (hh : before R J) : Cert f i w R q :=
  hq.reduce le_rfl hh

theorem Cert.pay (hq : Cert f i w J q) (le : w ≤ l) : Cert f i l J q :=
  hq.reduce le (fun e => e)

theorem Wins.reduce (le : n ≤ l) (hp : LeadsTo P Q) (hq : Wins f G i n Q q) :
    Wins f G i l P q :=
  Cert.reduce hq (bill_mono f i le) (fun e => ⟨e.1,hp e.2⟩)

theorem Wins.infer (hp : LeadsTo P Q) (hq : Wins f G i n Q q) :
    Wins f G i n P q :=
  Wins.reduce le_rfl hp hq

theorem Wins.pay (le : n ≤ l) (hq : Wins f G i n P q) : Wins f G i l P q :=
  Wins.reduce le (fun e => e) hq

theorem Wins.known (hq : Wins f G i n (add P (Play.known G)) q) :
    Wins f G i n P q :=
  Cert.infer hq (fun e => ⟨e.1,e.2,e.1.live⟩)

theorem Wins.impossible (h : ∀ {K : Type} [Field K] {W : Cells m K}, P K W → False) :
    Wins f G i n P q :=
  ⟨fun _ e => (h e.2).elim⟩

abbrev Ticket (d m k : ℕ) (I : Type) := Select (Desk d m k) (Emergence m) I

theorem receive {s : Ticket d m k I} {S : I → Prop} {p : I → Script d m k}
    (hs : ∀ {K : Type} [Field K] [DecidableEq K] (g : Gauge K) (x : Desk d m k K)
      {M : Surface m K}, J K M → Signals g s x S n 0)
    (hp : ∀ z, S z → Cert f i w J (p z)) : Cert f i (n+w) J (s p) := by
  constructor
  intro K _ _ g h j z a C b u D e hh
  rw [Nat.add_assoc]
  exact hs g _ hh _ _ _ p (Nat.zero_le _) (fun v hv => (hp v hv).run e hh)

theorem spend {s : Ticket d m k I} {S : I → Prop} {p : I → Script d m k}
    (hs : ∀ {K : Type} [Field K] [DecidableEq K] (g : Gauge K) (x : Desk d m k K)
      {W : Cells m K}, P K W → Signals g s x S (n*unitFee k) 0)
    (hp : ∀ z, S z → Wins f G i w P (p z)) :
    Wins f G i (n+w) P (s p) := by
  unfold Wins
  rw [bill_add]
  refine receive (S:=S) ?_ hp
  intro K _ _ g x _ h
  exact hs g x h.2

end Program

end Rank2.OnlineExposure
