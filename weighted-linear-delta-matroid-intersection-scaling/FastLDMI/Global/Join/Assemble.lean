import FastLDMI.Global.Join.Scheduled

/-! # Certification of the complete numerical backend -/

open Matrix Finset LDMI LDMI.Check Sum
namespace FastLDMI.Global
open Scaling Numeric Numeric.Entry Numeric.Entry.Code Numeric.Dispatch Numeric.Dynamic
  Polar Arbor Tier Tier.Panel Tier.Service Distance Gliding.Numeral Tier.Emit Envelope
noncomputable section

set_option synthInstance.maxSize 1800
variable {K : Type} [Field K] [DecidableEq K] {m i N D n x y r κ δ : ℕ}
    {p : Bank m i K} {v : Vouchers} {k : Prices}
    {T I W : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I] [DecidableEq W]
    {ε a b c d : ℝ} {G : MM.Kernels}

open Reduction.Physical

namespace Arithmetic

variable (q : Arithmetic ε) {z : Kit} {f : ScaleFees}

set_option maxRecDepth 2800
set_option maxHeartbeats 600000
theorem delivered {s : Margin.Settings} (h : z.Valid f) (d : 0 < D) (n x y : ℕ)
    (c : Margin.Chosen (size (labels n x y)) D 300 s)
    (id : s = parameters (size (labels n x y)) D)
    (b : Profile (q.common f D (size (labels n x y))) (size (labels n x y))
      r a (ε+exponent D)) :
    (q.backend z K n x y D s c).Runs r a (ε+exponent D) := by
  let i := labels n x y
  let N := size i
  let g := shape i c
  let e := z K (rows i) i N s.2.1 _ g
  have loaded : Installed e f _ N s.2.1 := h K (rows i) i N s.2.1 _ g
  obtain ⟨u,t⟩ := control (positive i) d
  rw [←id] at u t
  obtain ⟨j,p⟩ := q.cover (D:=D) g loaded u
  have w := p.supply g.vertex_pos g.room
  let m := rows i
  let l (v : Bank m i K) : Backend n x y K :=
    ⟨m,64,Slot m i K,g.vertex_pos,by decide,programs g.vertex_pos v,engine v⟩
  change (l (q.scheduled g D s e)).Runs r a (ε+exponent D)
  have eq : q.scheduled g D s e = q.driver g D e := by
    exact (congrArg (fun y => q.scheduled g D y e) id).trans (q.schedule g d e)
  rw [eq]
  refine ⟨_,_,_,_,_,_,slack D N,q.common f D N,w,(by decide : 0 < 64),rfl,?_,?_,?_⟩
  · dsimp only [l,engine,driver,Driver.cut]
    exact t
  · dsimp only [l,engine,driver]
    exact q.endpoints f g d
  · dsimp only [l,engine,driver]
    exact b

end Arithmetic

end
end FastLDMI.Global
