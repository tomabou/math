import FastLDMI.Execution.Boundary.Boot
import FastLDMI.Execution.Boundary.Pivot
import FastLDMI.Execution.Boundary.Consume
import FastLDMI.Execution.Boundary.Requests
import FastLDMI.Execution.Boundary.Write
import FastLDMI.Execution.Boundary.Reset

/-! # Admissible local expansions of every action-level instruction -/

open LDMI
namespace FastLDMI.Boundary
open CallTree Global Tier Tier.Panel Numeric Numeric.Entry
noncomputable section

set_option synthInstance.maxSize 2400
set_option maxRecDepth 3600
set_option maxHeartbeats 380000

variable {A B K : Type} {m i : ℕ} [Field K] [DecidableEq K]
variable {p : Bank m i K}

/-- A calculation and its local program have the very same operands.
An admissible expansion has neither a generic literal-return rule nor
a rule for inserting an arbitrary Pulse computation. -/
inductive Expand (p : Bank m i K) : {A : Type} → Pulse A → Script p A → Prop where
  | boot (h : 0 < m) (z : CallTree.Launch m i K) :
      Expand p (Global.boot (Tier.Emit.ordinal m) p.cfg (Global.terminal h i) z) (boot p h z)
  | forest (x : Raw.Page m i K) : Expand p (fetchStore x) (forest p x)
  | answer (x : Raw.Page m i K) : Expand p (fetchBits p x) (bits p x)
  | register (x : Raw.Page m i K) : Expand p (Global.commit x) (commit p x)
  | align (x : Raw.Page m i K) : Expand p (Pulse.ref x) (Script.slot x)
  | count (s : Finset (Tips m i)) : Expand p (Pulse.ref s) (Script.slot s)
  | zone (j : ℕ) : Expand p (zoneArgs p.n p.data.M p.cut j) (arguments p j)
  | reset (x : Archive m i K) : Expand p (Tier.Panel.reset p.cfg.right x) (reset p x)
  | blank (x : Archive m i K) : Expand p (blankOut x) (blank p x)
  | restore (x : Archive m i K) (Z) : Expand p (Global.restore p.cfg Z x) (restore p Z x)
  | build (x : Archive m i K) (Z) : Expand p (buildInput x Z) (prepareBuild p x Z)
  | start (r : Raw.Page m i K) (z x) : Expand p (writeStart r z x) (start p r z x)
  | upper (r : Raw.Page m i K) (z x Z G) : Expand p (writeUpper r z x Z G) (upper p r z x Z G)
  | band (x : Archive m i K) (e : Extra (Tips m i) (Fin i) K) : Expand p (Pulse.join x e) (Script.pair x e)
  | report (r : Raw.Page m i K) (g) : Expand p (writeReport r g) (report p r g)
  | maximum (x : Archive m i K) (w) : Expand p (Tier.Maximum.run p.cfg w x) (panel p .maximum w x)
  | consume (x : Archive m i K) (w b) : Expand p (Lower.consume p.cfg p.pricer w b x) (consume p w b x)
  | prepare (x : Archive m i K) (l : ℕ) : Expand p (Pulse.join x l) (Script.pair x l)
  | release (x : Archive m i K) (w) : Expand p (p.cfg.full w false x) (panel p .release w x)
  | size (r : Raw.Page m i K) (b) : Expand p (sizeInput b r) (size p b r)
  | query (r : Raw.Page m i K) (b s) (h : Fin m → Option ℕ) : Expand p (askInput b r s h) (ask p b r s h)
  | move (r : Raw.Page m i K) (b s) (g : Fin m → ℕ) : Expand p (askInput b r s g) (ask p b r s g)
  | high (r : Raw.Page m i K) (b s e g) : Expand p (highInput b r s e g) (high p b r s e g)
  | write (r : Raw.Page m i K) (w) : Expand p (writeAnswer r w) (answer p r w)
  | writeMove (r : Raw.Page m i K) (δ k j) :
      Expand p (Global.writeMove p.cfg.left r δ k j) (move p r δ k j)
  | writeLift (r : Raw.Page m i K) (δ e j) :
      Expand p (Global.writeLift p.cfg.left r δ p.high e j) (lift p r δ e j)

end
end FastLDMI.Boundary
