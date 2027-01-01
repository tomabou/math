import RMove
import RTinyJobFlags
import RSlice
import UTerminals

/-!
# Tests on selected terminals and search for an admissible probe

An admissible probe is found by a finite scan. Its output may share
a row with the interaction matrix, using the slice representation.
-/
set_option autoImplicit false
namespace SymbolicRank.Indexed
open Uniform

namespace Makes

variable {E : Type} {γ : Env E} {I : E → Type} [∀ w, Ix (I w)]
    {r u : ∀ w, Network (I w)} {S : ∀ w, Mask (I w)}

def liveMask (hi : Width γ I) (hr : N γ r) (o : Bool) (hs : VRead γ (fun _ => bit) S) :
    Makes γ (fun w => Job.liveMask (r w) o (S w)) (fun _ => vec bit) := by
  unfold Job.liveMask
  refine tab hi ?_
  intro D δ σ s i a
  refine (tinyLive (hi.sub s) (hr.sub s) o a).bind ?_
  intro T ε τ t b hb
  exact Makes.pure (Bit.and ((hs s i a).sub t) hb)

def terminals (hi : Width γ I) (hr : N γ r) (o : Bool) (hs : VRead γ (fun _ => bit) S) :
    Makes γ (fun w => Job.terminals (r w) o (S w)) (fun _ => bit) := by
  unfold Job.terminals
  refine every hi ?_
  intro D δ σ s i a
  refine (tinyLive (hi.sub s) (hr.sub s) o a).bind ?_
  intro T ε τ t b hb
  exact Makes.pure (Bit.or (Bit.not ((hs s i a).sub t)) hb)

def target (hi : Width γ I) (hr : N γ r) (o : Bool) (hs : VRead γ (fun _ => bit) S) :
    Makes γ (fun w => Job.target (r w) o (S w)) (fun _ => bit) := by
  unfold Job.target
  refine (terminals hi hr false hs).bind ?_
  intro D δ σ s i a
  refine (terminals (hi.sub s) (hr.sub s) true (hs.sub s)).bind ?_
  intro T ε τ t b hb
  exact Makes.pure (Bit.and (a.sub t) ((Bit.const (!o)).or hb))

def keeps (hi : Width γ I) (hr : N γ r) (hu : N γ u) (o : Bool) :
    Makes γ (fun w => Job.keeps (r w) (u w) o) (fun _ => bit) := by
  unfold Job.keeps
  refine every hi ?_
  intro D δ σ s i a
  refine (tinyLive (hi.sub s) (hr.sub s) o a).bind ?_
  intro T ε τ t x hx
  refine (tinyLive (hi.sub (s.trans t)) (hu.sub (s.trans t)) o (a.sub t)).bind ?_
  intro Z ζ ρ v y hy
  exact Makes.pure (Bit.or (Bit.not (hx.sub v)) hy)

def retain (hi : Width γ I) (hr : N γ r) (hu : N γ u) :
    Makes γ (fun w => Job.retain (r w) (u w)) (fun _ => bit) := by
  unfold Job.retain
  refine (keeps hi hr hu false).bind ?_
  intro D δ σ s i a
  refine (keeps (hi.sub s) (hr.sub s) (hu.sub s) true).bind ?_
  intro T ε τ t b hb
  exact Makes.pure (Bit.and (a.sub t) hb)

variable {i : ∀ w, I w × Bool} {c : E → Slot} {q : E → ℕ} {G : ∀ w, Fin (q w) → Slot}

def probe (hi : Width γ I) (hr : Reads γ (fun w => net (r w)))
    (o : Bool) (a : Index γ i) (hc : Wire γ c) :
    Makes γ (fun w => Job.probe (r w) o (i w).1 (i w).2 (c w)) (fun _ => probeNet) := by
  have d := hi.prod Width.bool
  cases o
  · exact Makes.pure (hr.left.join ((hr.left.asRow a d).join hr.right.right))
  · simp only [Job.probe,if_true]
    refine (vscale d hc ((hr.left.mat d).col a)).bind ?_
    intro D δ σ s w hw
    refine (vadd (d.sub s) (hr.right.right.vec.sub s) hw.vec).bind ?_
    intro T ε τ t v hv
    have x := hr.sub (s.trans t)
    exact Makes.pure (x.left.join (x.right.left.asSlice.join hv))

def checkProbe (hi : Width γ I) (hr : Reads γ (fun w => net (r w))) (o : Bool)
    (hs : VRead γ (fun _ => bit) S) (a : Index γ i) (hc : Wire γ c) :
    Makes γ (fun w => Job.checkProbe (r w) o (S w) (i w).1 (i w).2 (c w))
      (fun _ => opt probeNet) := by
  unfold Job.checkProbe
  refine (probe hi hr o a hc).bind ?_
  intro D δ σ s w hw
  refine (target (hi.sub s) (hw.probe (hi.sub s)) o (hs.sub s)).bind ?_
  intro T ε τ t v hv
  refine (nz (hc.sub (s.trans t))).bind ?_
  intro Z ζ ρ u ok hok
  exact Makes.pure ((Bit.and hok (hv.sub u)).ite (R := fun _ => opt probeNet)
    (hw.sub (t.trans u)).some Reads.none)

def findProbe (hi : Width γ I) (hq : Num γ q) (hr : Reads γ (fun w => net (r w)))
    (o : Bool) (hs : VRead γ (fun _ => bit) S) (a : Index γ i) (hg : V γ G) :
    Makes γ (fun w => Job.findProbe (r w) o (S w) (i w).1 (i w).2 (G w))
      (fun _ => probeNet) := by
  unfold Job.findProbe
  refine (scan (R := fun _ => probeNet) (I := fun w => Fin (q w))
    (f := fun w j => Job.checkProbe (r w) o (S w) (i w).1 (i w).2 (G w j)) hq ?_).bind ?_
  · intro D δ σ s j hj
    exact checkProbe (hi.sub s) (hr.sub s) o (hs.sub s) (a.sub s) (hg s j hj)
  · intro D δ σ s x hx
    exact Makes.pure (hx.getD (hr.asProbe.sub s))

end Makes
end SymbolicRank.Indexed
