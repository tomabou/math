import Rank2.Prime.WeightSlate

/-! All scalar labels come from fixed-size programs over the input, pivot and representative map. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

open Rank2.Internal.Cut (AddrV SelectV Track Mask)
open Rank2.Internal.Star (TableW)
open Frag
variable {K : Type} [Field K] [DecidableEq K] {g : Gauge K} {m d h w : ℕ}
    {A B : Wire} {x : A K} {W : Cells m K}
namespace Weight
open Atomic
variable {i j k v : Fin m} {p : Fin m → Fin m} {z : Fin d → K}
open Rank2.Internal.Star.Scout
open BoolMM
variable {r : Rule} {q : Gate} {L : Library d m} {B₀ : Polynomial ℕ}

namespace Gate
open Rank2.Prime.Weight.Expr

set_option maxHeartbeats 1200000 in
theorem cap_source (r : Rule) (q : Gate) (i j : Fin m) :
    cap (q.sourceF d r i j) ≤ tariff := by
  cases q <;> cases r <;> simp only [sourceF,normX,baseX,rawF,diffF,zeroF,alphaF,betaF,cells,pivot,ne,both,opposite,edge,Bridge.Scene.same,getGap,getR,getP,getH,box,Code.get,Code.atIdx,Code.sub,Code.divide,cap,tariff] <;> decide

set_option maxHeartbeats 1200000 in
theorem cap_target (r : Rule) (q : Gate) (i j : Fin m) :
    cap (q.targetF d r i j) ≤ tariff := by
  cases q <;> cases r <;> simp only [targetF,stepF,slopeF,offsetF,rep,Code.mul,
    normX,baseX,rawF,diffF,zeroF,alphaQ,betaQ,cells,pivot,ne,both,opposite,edge,Bridge.Scene.same,getGap,getR,getP,getH,box,Code.get,Code.atIdx,Code.sub,Code.divide,cap,tariff] <;> decide

variable (h₀ : Small g h z W)
include h₀

theorem source_ok :
    Charges g (q.sourceF d r) (slate z W v p) (q.source r W v) tariff (roof tariff h) := by
  intro i j
  apply cost (h₀.low v p) (cap_source ..)
  cases q <;> simp [sourceF,source,cells,pivot,slate]

theorem target_ok :
    Charges g (q.targetF d r) (slate z W v p) (q.target r W v p) tariff (roof tariff h) := by
  intro i j
  apply cost (h₀.low v p) (cap_target ..)
  cases q <;> simp [targetF,target,cells,pivot,slate,rep]

def check (o : Fin m) (L : Library d m) (r : Rule) (q : Gate) :=
  probe o L (q.lhsF d) (q.midF d) (q.rhsF d) (grid d m) (q.sourceF d r) (q.targetF d r)

def fee (m w : ℕ) := probeW m tariff w
def high (m h : ℕ) (P : Polynomial ℕ) := probeH m h (roof tariff h) P

theorem check_ok (o : Fin m) (hl : Correct L w B₀) :
    Yields g (check o L r q) (slate z W v p) (Found (q.bad r W v p))
      (fee m w) (high m h B₀) := by
  have hg := (Cost.fst (g := g) (B := WeightInput d m) (D := Both (AddrV m) (Track m))
    (y := (z,W)) (h := h) ⟨h₀.alphabet.2,h₀.data⟩ (v,p)).left
  exact probe_ok o hl (lhs_ok h₀) (mid_ok h₀) (rhs_ok h₀) hg h₀.alphabet
    (source_ok h₀) (target_ok h₀) (fun _ _ _ => Iff.rfl)

end Gate

end Weight

end Rank2.Prime
