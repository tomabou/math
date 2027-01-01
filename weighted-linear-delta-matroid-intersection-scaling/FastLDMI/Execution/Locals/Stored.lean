import FastLDMI.Execution.Locals.Boot
import FastLDMI.Execution.Locals.Panel
import FastLDMI.Execution.Locals.Pivot
import FastLDMI.Execution.Locals.Requests
import FastLDMI.Execution.Locals.Move
import FastLDMI.Execution.Locals.Reset
import FastLDMI.Execution.Boundary.Correct

/-! # Finite dispatch table for the twenty-six local operations

The operand tuple contains exactly the inputs of the corresponding
operation. The program uses only the tuple's projections. Neither a
local result nor a running time is an argument of the code. -/

open LDMI
namespace FastLDMI.Locals
open CallTree Global Tier Tier.Panel Numeric Numeric.Entry Boundary
noncomputable section

set_option synthInstance.maxSize 2500
set_option maxRecDepth 3600
set_option maxHeartbeats 320000

variable {Γ Δ E A B C K : Type} {m i : ℕ}
local notation "T" => Tips m i
local notation "I" => Fin i
local notation "V" => Axes T I
local notation "W" => Fin m
local notation "Mem" => Archive m i K
local notation "Pg" => Raw.Page m i K
local notation "TreeStore" => Arbor.Store V K
local notation "Snap" => Install.Snapshot T I K
local notation "SceneT" => Scene T I K W
variable {p : Bank m i K}

variable [Field K] [DecidableEq K]

inductive Stored (p : Bank m i K) :
    {A Γ : Type} → Pulse A → Γ → Plan m i K Γ A → Prop where
  | boot (h : 0 < m) (z : Launch m i K) :
      Stored p (Global.boot (Tier.Emit.ordinal m) p.cfg (Global.terminal h i) z) z
        (Locals.boot h .arg)
  | forest (x : Raw.Page m i K) :
      Stored p (fetchStore x) x
        (Locals.forest .arg)
  | answer (x : Raw.Page m i K) :
      Stored p (fetchBits p x) x
        (Locals.bits .arg)
  | register (x : Raw.Page m i K) :
      Stored p (Global.commit x) x
        (Locals.commit .arg)
  | align (x : Raw.Page m i K) :
      Stored p (Pulse.ref x) x
        (.read (.collect .arg))
  | count (s : Finset (Tips m i)) :
      Stored p (Pulse.ref s) s
        (.read (.collect .arg))
  | zone (j : ℕ) :
      Stored p (zoneArgs p.n p.data.M p.cut j) j
        (Locals.arguments .arg)
  | reset (x : Archive m i K) :
      Stored p (Tier.Panel.reset p.cfg.right x) x
        (Locals.reset .arg)
  | blank (x : Archive m i K) :
      Stored p (blankOut x) x
        (Locals.blank .arg)
  | restore (x : Archive m i K) (Z) :
      Stored p (Global.restore p.cfg Z x) (x,Z)
        (Locals.restore (.snd .arg) (.fst .arg))
  | build (x : Archive m i K) (Z) :
      Stored p (buildInput x Z) (x,Z)
        (Locals.prepareBuild (.fst .arg) (.snd .arg))
  | start (r : Raw.Page m i K) (z x) :
      Stored p (writeStart r z x) (r,z,x)
        (Locals.start (.fst .arg) (.fst (.snd .arg)) (.snd (.snd .arg)))
  | upper (r : Raw.Page m i K) (z x Z G) :
      Stored p (writeUpper r z x Z G) (r,z,x,Z,G)
        (Locals.upper (.fst .arg) (.fst (.snd .arg)) (.fst (.snd (.snd .arg))) (.fst (.snd (.snd (.snd .arg)))) (.snd (.snd (.snd (.snd .arg)))))
  | band (x : Archive m i K) (e : Extra (Tips m i) (Fin i) K) :
      Stored p (Pulse.join x e) (x,e)
        (.read (.pair (.fst .arg) (.snd .arg)))
  | report (r : Raw.Page m i K) (g) :
      Stored p (writeReport r g) (r,g)
        (Locals.report (.fst .arg) (.snd .arg))
  | maximum (x : Archive m i K) (w) :
      Stored p (Tier.Maximum.run p.cfg w x) (x,w)
        (Locals.panel .maximum (.snd .arg) (.fst .arg))
  | consume (x : Archive m i K) (w b) :
      Stored p (Lower.consume p.cfg p.pricer w b x) (x,w,b)
        (Locals.consume (.fst (.snd .arg)) (.snd (.snd .arg)) (.fst .arg))
  | prepare (x : Archive m i K) (l : ℕ) :
      Stored p (Pulse.join x l) (x,l)
        (.read (.pair (.fst .arg) (.snd .arg)))
  | release (x : Archive m i K) (w) :
      Stored p (p.cfg.full w false x) (x,w)
        (Locals.panel .release (.snd .arg) (.fst .arg))
  | size (r : Raw.Page m i K) (b) :
      Stored p (sizeInput b r) (r,b)
        (Locals.size (.snd .arg) (.fst .arg))
  | query (r : Raw.Page m i K) (b s) (h : Fin m → Option ℕ) :
      Stored p (askInput b r s h) (r,b,s,h)
        (Locals.ask (.fst (.snd .arg)) (.fst .arg) (.fst (.snd (.snd .arg))) (.snd (.snd (.snd .arg))))
  | move (r : Raw.Page m i K) (b s) (g : Fin m → ℕ) :
      Stored p (askInput b r s g) (r,b,s,g)
        (Locals.ask (.fst (.snd .arg)) (.fst .arg) (.fst (.snd (.snd .arg))) (.snd (.snd (.snd .arg))))
  | high (r : Raw.Page m i K) (b s e g) :
      Stored p (highInput b r s e g) (r,b,s,e,g)
        (Locals.high (.fst (.snd .arg)) (.fst .arg) (.fst (.snd (.snd .arg))) (.fst (.snd (.snd (.snd .arg)))) (.snd (.snd (.snd (.snd .arg)))))
  | write (r : Raw.Page m i K) (w) :
      Stored p (writeAnswer r w) (r,w)
        (Locals.answer (.fst .arg) (.snd .arg))
  | writeMove (r : Raw.Page m i K) (δ k j) :
      Stored p (Global.writeMove p.cfg.left r δ k j) (r,δ,k,j)
        (Locals.move (.fst .arg) (.fst (.snd .arg)) (.fst (.snd (.snd .arg))) (.snd (.snd (.snd .arg))))
  | writeLift (r : Raw.Page m i K) (δ e j) :
      Stored p (Global.writeLift p.cfg.left r δ p.high e j) (r,δ,e,j)
        (Locals.lift (.fst .arg) (.fst (.snd .arg)) (.fst (.snd (.snd .arg))) (.snd (.snd (.snd .arg))))

end
end FastLDMI.Locals
