import FastLDMI.Audit.CallTree.Names
import FastLDMI.Audit.CallTree.Contents

/-! # The actual Pulse programs used at the physical action boundary -/

namespace FastLDMI.CallTree
open Envelope Reduction Reduction.Physical Numeric Numeric.Entry Global
noncomputable section
set_option maxHeartbeats 250000
set_option synthInstance.maxSize 2500
set_option maxRecDepth 3500

variable {K : Type} [Field K] [DecidableEq K] {m i n x y : ℕ}
  {p : Bank m i K} {h : 0 < m}


open Polar Arbor Tier Tier.Panel
abbrev Tips (m i : ℕ) := Fin (Entry.Code.width m i)
abbrev Archive (m i : ℕ) (K : Type) := Memory (Tips m i) (Fin i) K

/-- Closed list of entry, exit, numerical and physical calculations.
The arguments are runtime inputs to these specific programs. -/
inductive Origin (p : Bank m i K) : Catalogue where
  | boot (h : 0 < m) (z : Launch m i K) :
      Origin p (Global.boot (Tier.Emit.ordinal m) p.cfg (Global.terminal h i) z)
  | forest (x : Raw.Page m i K) : Origin p (fetchStore x)
  | answer (x : Raw.Page m i K) : Origin p (fetchBits p x)
  | register (x : Raw.Page m i K) : Origin p (Global.commit x)
  | align (x : Raw.Page m i K) : Origin p (Pulse.ref x)
  | count (s : Finset (Tips m i)) : Origin p (Pulse.ref s)
  | zone (j : ℕ) : Origin p (zoneArgs p.n p.data.M p.cut j)
  | reset (x : Archive m i K) : Origin p (Tier.Panel.reset p.cfg.right x)
  | blank (x : Archive m i K) : Origin p (blankOut x)
  | restore (x : Archive m i K) (Z) : Origin p (Global.restore p.cfg Z x)
  | build (x : Archive m i K) (Z) : Origin p (buildInput x Z)
  | start (r : Raw.Page m i K) (z x) : Origin p (writeStart r z x)
  | upper (r : Raw.Page m i K) (z x Z G) : Origin p (writeUpper r z x Z G)
  | band (x : Archive m i K) (e : Extra (Tips m i) (Fin i) K) : Origin p (Pulse.join x e)
  | report (r : Raw.Page m i K) (g) : Origin p (writeReport r g)
  | maximum (x : Archive m i K) (w) : Origin p (Tier.Maximum.run p.cfg w x)
  | consume (x : Archive m i K) (w b) : Origin p (Lower.consume p.cfg p.pricer w b x)
  | prepare (x : Archive m i K) (l : ℕ) : Origin p (Pulse.join x l)
  | release (x : Archive m i K) (w) : Origin p (p.cfg.full w false x)
  | size (r : Raw.Page m i K) (b) : Origin p (sizeInput b r)
  | query (r : Raw.Page m i K) (b s) (h : Fin m → Option ℕ) : Origin p (askInput b r s h)
  | move (r : Raw.Page m i K) (b s) (g : Fin m → ℕ) : Origin p (askInput b r s g)
  | high (r : Raw.Page m i K) (b s e g) : Origin p (highInput b r s e g)
  | write (r : Raw.Page m i K) (w) : Origin p (writeAnswer r w)
  | writeMove (r : Raw.Page m i K) (δ k j) :
      Origin p (Global.writeMove p.cfg.left r δ k j)
  | writeLift (r : Raw.Page m i K) (δ e j) :
      Origin p (Global.writeLift p.cfg.left r δ p.high e j)

end
end FastLDMI.CallTree
