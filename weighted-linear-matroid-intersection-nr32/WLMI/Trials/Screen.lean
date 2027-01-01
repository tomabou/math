import WLMI.Extension.RollTrial
import WLMI.Random.EitherTrial

/-! # Accepting a proposal only after a check in the original field -/

noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Uniform
open Function Finset LV Model WLMI.Flag
variable {K : Type} [Field K] {r n m l d p a b t u j k : ℕ}
open Scalar Model.Build
variable [DecidableEq K] {X : Type}
variable {T E : Type} [Field T] [Field E] [Algebra T E] [DecidableEq T] {c : Ticket d}

open Skin.Final
variable {L : Type} [Field L] [DecidableEq L]
open Border
variable {Z : Type} {v : ℕ} {D F : Tab K r n} {w : Wt n} {x : Dummy.Points r}

variable (E₀ : Gauss.Rect K r r a) (R : MM.Product K r (Dummy.size r n) r v)
  (hr : 0 < r) (s : Source Z)
  (p₀ : Jet K (Full K r n × Z) (SignedPrice (Dummy.size r n)))

set_option maxHeartbeats 150000

def verdictFee (r n a v : ℕ) :=
  1000*(Dummy.size r n+1)*(r+1)+10+judgeFee r n a v

def verdict (A : MM.Product K r (Dummy.size r n) r v) :
    Build K (fun y : (Full K r n × Z) × SignedPrice (Dummy.size r n) =>
      Border.inspect (n:=n) E₀ (y.1.1,Skin.decode (Border.first hr n) r y.2)) (verdictFee r n a v) := by
  apply Build.limit
  · exact (pair (atom .fst).proj₁ ((atom .snd).seq
      (Skin.decodeCode (Border.first hr n) r))).seq (judge (n:=n) E₀ A)
  · unfold verdictFee; omega

def screen (t : ℕ) : LV.Program K (Full K r n) (Option (Lab r n)) (Z × p₀.Space) :=
  shared s (p₀.guarded t (verdict (n:=n) (Z:=Z) E₀ hr R).program)

mirror_code WLMI.Uniform.verdict
mirror_code WLMI.Uniform.screen

abbrev padded (x : Dummy.Points r) (D F : Tab K r n) (w : Wt n) : Full K r n :=
  (Dummy.side true x D,Dummy.side false x F,Dummy.weight r w)

theorem screen_safe (t : ℕ) :
    Safe (screen E₀ R hr s p₀ t) (padded x D F w) (honest D F w) :=
  shared_safe _ fun _ => Jet.guarded_safe _ _ (verdict (n:=n) (Z:=Z) E₀ hr R) _ _
    (fun _ _ => Border.sound E₀)

def screenFee (r n a v t : ℕ) := t+(t+15+3*t+verdictFee r n a v)+8

theorem screen_fast (hs : s.cost ≤ t) (hc : p₀.cost ≤ t) (y : Full K r n) :
    LV.Fast (screen E₀ R hr s p₀ t) y (screenFee r n a v t) := by
  intro w
  apply (shared_fast s (p:=p₀.guarded t (verdict (n:=n) (Z:=Z) E₀ hr R).program)
    (x:=y) (fun _ => Jet.guarded_fast p₀ t (verdict (n:=n) (Z:=Z) E₀ hr R) _) w).trans
  unfold screenFee; omega

theorem screen_success [Fintype Z] [Fintype p₀.Space] {H : Z → Prop}
    (hx : Dummy.Hits K x) (hb : 2*b ≤ 2^l) (hm : Fintype.card Z ≤ m*mass H)
    (hp : ∀ z, H z → p₀.Gives l (padded x D F w,z) b t (Claim (padded x D F w))) :
    Success (screen E₀ R hr s p₀ t) (padded x D F w) (m*2) := by
  apply shared_success s hm
  intro z hz
  exact Jet.guarded_success (verdict (n:=n) (Z:=Z) E₀ hr R) (hp z hz) hb
    (fun _ hy => enough E₀ (D:=D) (F:=F) (w:=w) hx (decode_claim hr hy))

end WLMI.Uniform
