import WLMI.Uniformity.TwinModerate
import WLMI.Tensors.StaticArray

/-! # The same static index selectors over each scalar field -/

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

mirror_code WLMI.Weave.dispatchCode
mirror_code WLMI.Weave.staticY
mirror_code WLMI.Weave.staticCode
mirror_code WLMI.Weave.staticWith
mirror_code WLMI.Weave.static

namespace WLMI.Twin
open Model

/-- The parameters are mathematical. No field metadata are passed to a command. -/
structure World where
  El : Type
  [scalar : Field El]
  [zeroTest : DecidableEq El]

attribute [instance] World.scalar World.zeroTest

abbrev world (K : Type) [Field K] [DecidableEq K] : World := @World.mk K inferInstance inferInstance

abbrev Family := World → Type

abbrev Local (X : Family) :=
  ∀ {a b : World}, Link a.El b.El → Link (X a) (X b)

abbrev scalar : Family := World.El
abbrev scalarRel : Local scalar := fun s => s

abbrev arr (n : ℕ) : Family := fun w => Fin n → w.El
abbrev arrRel (n : ℕ) : Local (arr n) := fun s => vec (Fin n) s

structure Common {X Y : Family} (I : Local X) (J : Local Y) (t : ℕ) where
  val : ∀ w, X w → Y w
  impl : ∀ w, Build w.El (val w) t
  twins : ∀ (a b : World) (s : Link a.El b.El),
    Program s (I (a:=a) (b:=b) s) (J (a:=a) (b:=b) s) (impl a).program (impl b).program

def Common.limit {X Y : Family} {I : Local X} {J : Local Y} {t u : ℕ}
    (p : Common I J t) (h : t ≤ u) : Common I J u :=
  ⟨p.val,fun w => (p.impl w).limit h,p.twins⟩

end WLMI.Twin
