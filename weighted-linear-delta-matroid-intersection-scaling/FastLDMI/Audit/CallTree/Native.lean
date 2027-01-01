import FastLDMI.Audit.CallTree.Boundary

/-! # The installed storage and machine are concrete raw operations -/

open Matrix Finset LDMI LDMI.Check Sum
namespace FastLDMI.Global
open Scaling Numeric Numeric.Entry Numeric.Entry.Code Numeric.Dispatch Numeric.Dynamic
  Polar Arbor Tier Tier.Panel Tier.Service Distance Gliding.Numeral Tier.Emit Envelope
  Reduction.Physical
noncomputable section
set_option synthInstance.maxSize 2500
set_option maxRecDepth 3500
set_option maxHeartbeats 270000

variable {K : Type} [Field K] [DecidableEq K] {D n x y m i : ℕ} {ε : ℝ}


def Raw.package (n x y : ℕ) (h : 0 < m) (p : Bank m (labels n x y) K) :
    Backend n x y K :=
  ⟨m,64,Raw.Page m _ K,h,by decide,Raw.storage h p,Raw.machine p⟩

def Raw.Native (w : Backend n x y K) : Prop :=
  ∃ (m : ℕ) (h : 0 < m) (p : Bank m (labels n x y) K) (v : Vouchers) (k : Prices),
    w = Raw.package n x y h p ∧ Covered p v k

theorem Raw.Native.rigid {w : Backend n x y K} (r : Raw.Native w) :
    CallTree.Rigid w := by
  obtain ⟨m,h,p,v,k,rfl,a⟩ := r
  exact ⟨Raw.determinate h p,Raw.deterministic a⟩

def Program.Native (P : Program) :=
  ∀ (K : Type) [Field K] [DecidableEq K] (n x y : ℕ), Raw.Native (P.pages K n x y)

theorem Program.Native.rigid {P : Program} (r : P.Native) : P.Rigid :=
  fun K _ _ n x y => (r K n x y).rigid

theorem Arithmetic.readyAt (q : Arithmetic ε) (d : 0 < D)
    {z : Kit} {f : ScaleFees} (h : z.Valid f) (i : ℕ) {s : Margin.Settings}
    (c : Margin.Chosen (size i) D 300 s) (id : s = parameters (size i) D) :
    let g := shape i c
    let e := z K (rows i) i (size i) s.2.1 _ g
    ∃ v k, Covered (q.scheduled g D s e) v k := by
  let g := shape i c
  let e := z K (rows i) i (size i) s.2.1 _ g
  have installed : Installed e f _ (size i) s.2.1 := h K (rows i) i (size i) s.2.1 _ g
  obtain ⟨u,_⟩ := Arithmetic.control (positive i) d
  rw [←id] at u
  obtain ⟨_,w⟩ := q.cover (D:=D) g installed u
  have eq : q.scheduled g D s e = q.driver g D e :=
    (congrArg (fun y => q.scheduled g D y e) id).trans (q.schedule g d e)
  change ∃ v k, Covered (q.scheduled g D s e) v k
  rw [eq]
  exact ⟨_,_,w⟩

theorem Arithmetic.native (q : Arithmetic ε) (d : 0 < D)
    {z : Kit} {f : ScaleFees} (h : z.Valid f) :
    (q.program d z).Native := by
  intro K _ _ n x y
  let c := prepareDims_chosen d n x y
  obtain ⟨v,k,r⟩ := q.readyAt (K:=K) d h (labels n x y) c rfl
  exact ⟨_,(shape _ c).vertex_pos,_,v,k,rfl,r⟩

end
end FastLDMI.Global
