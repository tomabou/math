import FastLDMI.Global.Raw.Profile

/-! # Deliver the physical controller computed by setup -/

open Matrix Finset LDMI LDMI.Check Sum
namespace FastLDMI.Global.Raw
open Scaling Numeric Numeric.Entry Numeric.Entry.Code Numeric.Dispatch Numeric.Dynamic
  Polar Arbor Tier Tier.Panel Tier.Service Distance Gliding.Numeral Tier.Emit Envelope
  Reduction.Physical
noncomputable section

set_option synthInstance.maxSize 2300
variable {K : Type} [Field K] [DecidableEq K] {m i N D n h u α : ℕ}
    {v : Vouchers} {k : Prices}
    {ε a c : ℝ} {G : MM.Kernels}


set_option maxHeartbeats 550000

variable {x y W k₀ r : ℕ} {δ : ℝ}
set_option maxRecDepth 3000
open Arithmetic
variable (q : Arithmetic ε) {z : Kit} {f : ScaleFees}

theorem delivered {s : Margin.Settings} (h : z.Valid f) (d : 0 < D) (n x y : ℕ)
    (c : Margin.Chosen (size (labels n x y)) D 300 s)
    (id : s = parameters (size (labels n x y)) D)
    (b : Profile (q.common f D (size (labels n x y))) (size (labels n x y))
      r a (ε+exponent D)) (gap : 2*(ε+exponent D) < δ)
    {J : IntegerInput n x y K} (hj : IsSkew J) :
    Guaranteed (backend q z K n x y D s c).task J (constant r a (ε+exponent D) δ) δ := by
  let i := labels n x y
  let N := size i
  let g := shape i c
  let e := z K (rows i) i N s.2.1 _ g
  have loaded : Installed e f _ N s.2.1 := h K (rows i) i N s.2.1 _ g
  obtain ⟨u,t⟩ := control (positive i) d
  rw [←id] at u t
  obtain ⟨j,p⟩ := q.cover (D:=D) g loaded u
  let m := rows i
  let l (v : Bank m i K) : Backend n x y K :=
    ⟨m,64,Page m i K,g.vertex_pos,by decide,storage g.vertex_pos v,machine v⟩
  change Guaranteed (l (q.scheduled g D s e)).task J _ _
  have eq : q.scheduled g D s e = q.driver g D e := by
    exact (congrArg (fun y => q.scheduled g D y e) id).trans (q.schedule g d e)
  rw [eq]
  refine guarantees (f:=slack D N) (u:=q.common f D N) p g.vertex_pos g.room
    (by decide : 64 ≤ 256) (by decide : 0 < 64) rfl ?_ ?_ ?_ gap hj
  · dsimp only [driver,Driver.cut]
    exact t
  · dsimp only [driver]
    exact q.endpoints f g d
  · dsimp only [driver]
    exact b

end
end FastLDMI.Global.Raw
