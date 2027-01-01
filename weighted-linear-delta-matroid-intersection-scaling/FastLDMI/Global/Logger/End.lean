import FastLDMI.Global.Logger.Types

/-! # The exact final matrix and the mandatory set agree with the input -/

open Matrix Finset LDMI LDMI.Check Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Logger
open Scaling Numeric Numeric.Entry Numeric.Entry.Code Numeric.Dispatch Numeric.Dynamic
  Polar Arbor Tier Tier.Panel Tier.Service Distance Gliding.Numeral Tier.Emit Envelope
  TS2.Recursive
noncomputable section

set_option synthInstance.maxSize 2300
variable {K : Type} [Field K] [DecidableEq K] {m i N D n h u α f : ℕ}
    {p : Bank (rows i) i K} {v : Vouchers} {k : Prices}
    {ε a : ℝ} {G : MM.Kernels}


open Numeric.Entry.StorageOps

variable {x y : EntryValue i K} {z : Result i K} {s : Bundle i K} {l : List (PairTable i K)}
    {A : First.M i K} {B : ChartMat i K} {b c : Fin i → ℤ} {γ : ℕ}


def Unique (A : First.M i K) := ∀ d, Complete A d ↔ d = univ

theorem Unique.some (h : Unique A) : ∃ d, Complete A d :=
  ⟨univ,(h _).mpr rfl⟩

structure Final (p : Bank (rows i) i K) (A : First.M i K) (b : Fin i → ℤ)
    (s : Bundle i K) (B : ChartMat i K) : Prop where
  reached : Reached B s.1.2.raw.label
  ordinary : Ordinary s.1.2.raw.label s.1.2.raw.raw.mem.snap.tree
  mask : Scaling.support s.1.1 = univ
  digit : (engine p).FinishedDigit B b s.1.2
  valid : Complete B = Complete A
  past : History A B s.2
  ready : Clear p.data.M s.1.2.raw

theorem finish_state (h : Unique A) (q : Saved p A b s) : ∃ B, Final p A b s B := by
  obtain ⟨u,v,B,j,k,g,e⟩ := q
  obtain ⟨r,t⟩ := engine_good g.normal.toGood
  have a := r.actual.exact
  rw [e] at a
  have z : s.1.2.raw.label.origin = univ := by
    apply (h _).mp; rw [← k]; exact g.minimum.1
  exact ⟨B,⟨a,g.done,z,t.origin.1⟩,r.actual.finish v.clean t,u.trans z,g,k,j,v⟩

theorem complete (w : Covered p v k) (a : cond p f)
    (j : History A B l) (t : x.raw.raw.seed = B)
    (d : Loaded (engine p) (cache p v) (Complete A) B b x p.scale (weightPrice v k))
    (cmp : (engine p).Comparator B b x) :
    ∃ z, Saved p A b (z,l) ∧
      Task.Under (((legal p).entries (room i)).finish (engine p)) x z
        (Engine.digitCost p.n p.data.M f (7*weightPrice v k) + (readCost i+2+2+4+1)+1) := by
  obtain ⟨y,c,r,out,clr,q⟩ :=
    d.active.solve (board w).dimensions d.good d.fresh d.zero d.reset a cmp
  obtain ⟨mask,⟨k',u,g⟩,eq⟩ := (board w).read out clr
  have read : Task.Under ((legal p).entries (room i)).read y mask (readCost i+2) :=
    ⟨_,.run u,by simp only [Clock.fields];omega⟩
  have upper : Task.Under (Entries.run (engine p)) x y
      (Engine.digitCost p.n p.data.M f (7*weightPrice v k)) :=
    ⟨c.total,⟨c,r,rfl⟩,q⟩
  exact ⟨(mask,y),⟨eq,clr,B,j,d.family,out,Eq.trans (digit r) t⟩,
    upper.seq (read.save.seq (Entries.project.done (y,mask)))⟩

end
end FastLDMI.Global.Logger
