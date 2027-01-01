import FastLDMI.Global.Concrete.Build

/-! # Removing the history-dependent proof accounts before running a marked search

The positive-price handlers below are assembled directly from their four
physical subroutines. No pending-debt potential or feasibility predicate
needs to be passed in, even on recursive calls. -/

open Matrix Finset LDMI LDMI.Check Sum
namespace FastLDMI.Audit.ChoiceErase
open Scaling Numeric Numeric.Entry Numeric.Entry.Code Numeric.Dispatch Numeric.Dynamic
  Polar Arbor Tier Tier.Panel Tier.Service Distance Gliding.Numeral Tier.Emit Envelope
  Reduction.Physical Global Global.Finder Global.Concrete
noncomputable section

set_option synthInstance.maxSize 2300
set_option maxRecDepth 3000
variable {K : Type} [Field K] [DecidableEq K] {m i n u N B : ℕ} {data : Label m i}
  {T I : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]

def working (r : Cache.Rig T I K n) (p : Plate.Process T I K) : Marked.Side T I K :=
  ⟨r.install,r.next,r.update,r.locate p,fun _ _ _ => True,fun _ => 0⟩

/-- One can ignore arbitrary substitutes for both semantic fields, even if a
substitute is uncomputable. Equality includes the entire indexed time relations. -/
theorem arbitrary_accounts (r : Cache.Rig (Term m i) (Fin i) K n)
    (p : Plate.Process (Term m i) (Fin i) K)
    (g : MM.Kernels) (t : Marked.Handler (Term m i) (Fin i) K)
    (a : Chart (Term m i) (Fin i) K → Store (Axes (Term m i) (Fin i)) K →
      Cargo (Term m i) (Fin i) K → Prop)
    (b : Cargo (Term m i) (Fin i) K → ℕ) (d : Label m i) :
    clear (Marked.high (Marked.control g t
      ⟨r.install,r.next,r.update,r.locate p,a,b⟩) d) =
    clear (Marked.high (Marked.control g t (working r p)) d) := by
  rw [← high_eq]
  rfl

open Global.Spiral Global.Cache.Rig

def directDispatch (z : Hardware) (v : z.Valid) (h : Geometry m i N u data)
    (s : Tied.Source K) (x : Controls B N m i data.M) : Rack (Term m i) (Fin i) K :=
  let r := resize x.slots_ok (z.raw K h x)
  let p := z.root v m i N x.useTies s x.width
  let t : Marked.Handler (Term m i) (Fin i) K :=
    Summit.handler z.kernels (both m i) data.M x.maxDepth h.size.pos
  clear (Marked.high (Marked.control z.kernels t (working r p)) data)

theorem dispatch_direct (z : Hardware) (v : z.Valid) (h : Geometry m i N u data)
    (s : Tied.Source K) (x : Controls B N m i data.M) :
    z.dispatch v h s x = directDispatch z v h s x := rfl

def directEquipment (x : Hardware) (v : x.Valid) (h : Geometry m i N u data)
    (s : Tied.Source K) : Equipment m i K :=
  ⟨staged (stamp x.threshold N m i data.M) (directDispatch x v h s),
   Gliding.Convoy.program x.kernels K m i N u data h,unitMotion x.kernels h⟩

variable {x : Hardware}

/-- Construct the refinement proof only *after* the executable part of this
step has been given, without any invocation of `Cache.Rig.side`. -/
def directStep (v : x.Valid) (K : Type) [Field K] [DecidableEq K] (N : ℕ)
    (r : Prior x K N) : AtSize x K N := fun _ _ _ _ h =>
  ⟨directEquipment x v h (source v r),by
    intro s e
    subst x
    exact refinement s h r⟩

def directBuild (v : x.Valid) (K : Type) [Field K] [DecidableEq K] (N : ℕ) :
    AtSize x K N :=
  Nat.strongRecOn (motive:=AtSize x K) N (directStep v K)

def directProgram (x : Hardware) (v : x.Valid) : Program :=
  ⟨x.degree,v.positive,x.kernels,fun K _ _ m i N u data h =>
    (directBuild v K N m i u data h).1⟩

theorem program_direct (x : Hardware) (v : x.Valid) :
    x.program v = directProgram x v := rfl

theorem physical_direct (x : Hardware) (v : x.Valid) {K : Type} [Field K] {z : K → Bool}
    (test : ZeroOracle z) {a b : ℕ} (J : IntegerInput n a b K)
    (s : LDMI.Result n a b) (t : ℕ) :
    (x.program v).Physical test J s t ↔ (directProgram x v).Physical test J s t := Iff.rfl

end
end FastLDMI.Audit.ChoiceErase
