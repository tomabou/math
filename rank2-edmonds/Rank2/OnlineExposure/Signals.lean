import Rank2.OnlineExposure.Handoff
import Rank2.OnlineExposure.Labels

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineExposure
open Online Internal Internal.Cut Audit
variable {m d k L c a b : ℕ} {A B : Wire}
variable {K I J : Type} {N n l i w j u : ℕ} {D : Wire}


abbrev Select (A B : Wire) (I : Type) := (I → Cmd A B) → Cmd A B

variable [Field K] [DecidableEq K] {g : Gauge K} {x : A K}
    {P : I → Prop} {h H : ℕ}

def Signals (g : Gauge K) (q : Select A B I) (x : A K) (P : I → Prop) (w h : ℕ) :=
  ∀ (R : B K → Prop) (n H : ℕ) (k : I → Cmd A B), h ≤ H →
    (∀ i, P i → Yields g (k i).code x R n H) →
    Yields g (q k).code x R (w+n) H

theorem Signals.weaken {q : Select A B I} {Q : I → Prop}
    (hq : Signals g q x P w h) (hp : ∀ i, P i → Q i) (hw : w ≤ n) (hh : h ≤ H) :
    Signals g q x Q n H := by
  intro R j u k hu hk
  exact (hq R j u k (hh.trans hu) (fun i e => hk i (hp i e))).weaken
    (Nat.add_le_add_right hw _) le_rfl

theorem Signals.hand {r : Route D I} {p : Code A D} (R : Reader r) (e : EC p c a)
    {hc : c ≤ speed} {ha : a ≤ reserve} (z : D K) (hp : Cost g p x z w h)
    (hs : P (r.value z)) (hf : w+r.fee 0 ≤ j) :
    Signals (B:=B) g (fun k => Cmd.hand R e k hc ha) x P j h := by
  intro U n H k hH hk
  refine (Cmd.hand_ok R e (hc:=hc) (ha:=ha) (P:=P) (T:=U)
    (k:=k) (w:=w) ⟨z,hp.weaken le_rfl hH,hs⟩ hk).weaken ?_ le_rfl
  omega

abbrev MaskBits (m : ℕ) := Fin m → Bool
abbrev EdgeBits (m : ℕ) := Fin m → Fin m → Bool

def carrier (x : MaskBits m) : Set (Fin m) := {i | x i = true}
def relation (a : EdgeBits m) : Grow.Relation m := fun i j => a i j = true

theorem included_carrier (x : MaskBits m) : included (carrier x) = x := by
  funext i
  exact Bool.eq_iff_iff.mpr (mem_included _ _)

end Rank2.OnlineExposure
