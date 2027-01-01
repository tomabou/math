import WLMI.SetupHeight.GateCalls
import WLMI.SetupHeight.ThreadRuntime

/-! # The seven scalar replacements of the sampled-field interpreter -/
noncomputable section
namespace WLMI.GateBits
open WLMI.History WLMI.BodyHeight WLMI.Model WLMI.Height
open WLMI.Twin (tree Instruction)
open WLMI.PivotBits.TraceCheck
open WLMI.TallBits (eqQ matLink)
open WLMI.Uniform WLMI.Scalar WLMI.ThreadBits
variable {d U : ℕ} {c : Uniform.Ticket d} {E : Type} [Field E] [Algebra ℚ E]

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

def operations (Q : MM.Square) (hd : 0 < d) : Instruction → Twin.Tree
  | .kzero => tree ((dynamic (engine Q hd)).kzero (X:=Unit))
  | .kone => tree ((dynamic (engine Q hd)).kone (X:=Unit))
  | .kadd => tree (dynamic (engine Q hd)).kadd
  | .ksub => tree (dynamic (engine Q hd)).ksub
  | .kmul => tree (dynamic (engine Q hd)).kmul
  | .kinv => tree (dynamic (engine Q hd)).kinv
  | .test => tree (dynamic (engine Q hd)).test
  | o => .seq (.atom .snd) (.atom o)

theorem matches_dynamic (Q : MM.Square) (hd : 0 < d) (p : Generator ℚ E c) :
    Matches (K:=FieldVec p.b) (dynamic (engine Q hd)) (operations Q hd) := by
  intro X Y f a
  cases a <;> rfl

theorem plain_operations (Q : MM.Square) (hd : 0 < d) (o : Instruction)
    (h : light o = true) : plain (operations Q hd o) = true := by
  cases o <;> first | rfl | cases h

theorem ordinary_operations (Q : MM.Square) (hd : 0 < d) (o : Instruction)
    (h : ordinary o = true) : operations Q hd o = .seq (.atom .snd) (.atom o) := by
  cases o <;> first | rfl | cases h

def fits (Q : MM.Square) (d U : ℕ) :=
  2000*(d+1)^6+Gauss.bound (Gauss.stretch (a:=2) (d:=1) Q (2*d)) d < U

def runtime [NeZero d] (p : Generator ℚ E c) (Q : MM.Square) (hu : fits Q d U) :
    Runtime (FieldVec p.b) where
  D := Gauss.Sq ℚ d
  s := dynamic (engine Q (NeZero.pos d))
  z := companion ℚ c
  U := U
  link := vector d
  data := matLink d d
  gates := operations Q (NeZero.pos d)
  spec := p.dynamic_spec _ hu
  realizes := matches_dynamic Q (NeZero.pos d) p
  paired := Twin.Proofs.WLMI.Uniform.dynamic eqQ _ _
    (Twin.Proofs.WLMI.Gauss.fast eqQ (a:=2) (d:=1) Q (by decide) (NeZero.pos d) le_rfl le_rfl)
  plain_gates := plain_operations _ _
  plain_atom := ordinary_operations _ _

end WLMI.GateBits
end
