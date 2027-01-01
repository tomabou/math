import RTiny
import RBranches

/-!
# First-order commands for the channels of a transfer

A block index and a Boolean channel determine a single address. The
three output flags are stored as two pairs of Boolean words.
-/
set_option autoImplicit false
namespace SymbolicRank.Indexed
open Uniform

abbrev shortFlags : Image PairFlags :=
  fun f => both (bit f.old) (both (bit f.edge) (bit f.keep))

variable {E : Type} {γ : Env E} {I : E → Type} [∀ w, Ix (I w)]
    {i j : ∀ w, I w} {r : ∀ w, Network (I w)}

def Reads.shortFlags {a b c : E → Bool} (ha : Bit γ a) (hb : Bit γ b) (hc : Bit γ c) :
    Reads γ (fun w => Indexed.shortFlags ⟨a w,b w,c w⟩) :=
  ha.join (hb.join hc)

def Index.channel (hi : Index γ i) (k : Bool) :
    Index γ (fun w => (i w,k)) := by
  have hk : Index γ (fun _ => k) := by
    cases k
    · exact Num.lit 0
    · exact Num.lit 1
  exact hi.prod hk Width.bool

namespace Makes

def tinyDot {a b x y : E → Slot} (ha : Wire γ a) (hb : Wire γ b)
    (hx : Wire γ x) (hy : Wire γ y) :
    Makes γ (fun w => Job.tinyDot (a w) (b w) (x w) (y w)) (fun _ => wire) := by
  unfold Job.tinyDot
  refine (mul ha hx).bind ?_
  intro D δ σ s u hu
  refine (mul (hb.sub s) (hy.sub s)).bind ?_
  intro Z ζ ρ t v hv
  exact add (hu.sub t) hv

def tinyLive (_hI : Width γ I) (hr : N γ r) (o : Bool) (hi : Index γ i) :
    Makes γ (fun w => Job.tinyLive (r w) o (i w)) (fun _ => bit) := by
  have channel (k : Bool) : Wire γ (fun w =>
      if o then (r w).out (i w,k) else (r w).inp (i w,k)) := by
    cases o
    · exact hr.inp.get (hi.channel k)
    · exact hr.out.get (hi.channel k)
  unfold Job.tinyLive
  refine (nz (channel false)).bind ?_
  intro D δ σ s u hu
  refine (nz ((channel true).sub s)).bind ?_
  intro Z ζ ρ t v hv
  exact Makes.pure (Bit.or (hu.sub t) hv)

def tinyH (hr : N γ r) (hi : Index γ i) (hj : Index γ j) :
    Makes γ (fun w => Job.tinyH (r w) (i w) (j w)) (fun _ => wire) := by
  have row (k : Bool) := tinyDot
    (hr.coeff.get (hi.channel k) (hj.channel false))
    (hr.coeff.get (hi.channel k) (hj.channel true))
    (hr.inp.get (hj.channel false)) (hr.inp.get (hj.channel true))
  unfold Job.tinyH
  refine (row false).bind ?_
  intro D δ σ s u hu
  refine ((row true).sub s).bind ?_
  intro Z ζ ρ t v hv
  exact tinyDot ((hr.out.get (hi.channel false)).sub (s.trans t))
    ((hr.out.get (hi.channel true)).sub (s.trans t)) (hu.sub t) hv

def tinyHnz (hr : N γ r) (hi : Index γ i) (hj : Index γ j) :
    Makes γ (fun w => Job.tinyHnz (r w) (i w) (j w)) (fun _ => bit) := by
  unfold Job.tinyHnz
  refine (tinyH hr hi hj).bind ?_
  exact fun _ _ hz => nz hz

def tinyFlags {old : E → Bool} (hI : Width γ I) (hr : N γ r)
    (hi : Index γ i) (hj : Index γ j) (ho : Bit γ old) :
    Makes γ (fun w => Job.tinyFlags (r w) (i w) (j w) (old w)) (fun _ => shortFlags) := by
  unfold Job.tinyFlags
  refine (tinyHnz hr hi hj).bind ?_
  intro D δ σ s edge he
  refine (tinyLive (hI.sub s) (hr.sub s) false (hi.sub s)).bind ?_
  intro Z ζ ρ t inp hin
  refine (tinyLive (hI.sub (s.trans t)) (hr.sub (s.trans t)) true (hi.sub (s.trans t))).bind ?_
  intro U η τ l out hout
  have a := ho.sub (s.trans (t.trans l))
  have b : Bit η (fun w => edge (ρ (τ w))) := he.sub (t.trans l)
  exact Makes.pure (Reads.shortFlags a b (Bit.and (Bit.and (hin.sub l) hout) (a.not.or b)))

end Makes
end SymbolicRank.Indexed
