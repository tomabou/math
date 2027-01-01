import FastLDMI.Global.Finder.Ledger
import FastLDMI.Window.Layering.Orient

/-! # A shallow reorientation keeps the unresolved suffix of every root path -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Global.Finder
open Polar Arbor
noncomputable section

namespace Path
open Stability FastLDMI.Motion Isle
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {P Q : Arbor.Input V K} {h i j k : V} {L M N : Matrix V V K}
    {C D E : Finset V} {q : V → ℤ} {f : V → K} {x y z : Store V K}
    {d : FastLDMI.Motion.Decision V K} {a : V → Twig V K} {b : Bed V K} {u l p : ℤ}
    {τ : Twig V K} {n r A : ℕ}

open Gliding Gliding.Conform Tier.Sectional
variable {o : Store V K} {g : V → K}

theorem stitch (s : Seam (· ∈ C) h l f x z) (p : i ∈ C) (e : Lens (· ∈ C) z o)
    (b : x.nodes h = .fork l g o.toBed o.nodes) :
    path univ x i = ⟨C,h,o⟩ :: path univ z i := by
  have u : z.m i ∈ C := (s.closed (s.fixed i)).mpr p
  have a : Meter.group univ x.m h = C := by ext j; simp [Meter.group,s.label]
  have k : Meter.group C o.m (o.m i) = Meter.group univ z.m (z.m i) := by
    ext j
    rw [Meter.group,Meter.group,e.names _ p,mem_filter,mem_filter]
    simp only [mem_univ,true_and]
    refine ⟨fun ⟨a,x⟩ => (e.names _ a).symm.trans x,fun v => ?_⟩
    have b := (s.closed v).mpr p
    exact ⟨b,(e.names _ b).trans v⟩
  rw [path,s.root p,a,b,line,path]
  rw [k,e.names _ p,e.node _ u]

theorem alongside (s : Seam (· ∈ C) h l f x z) (p : i ∉ C) :
    path univ x i = path univ z i := by
  have v : Meter.group univ x.m (x.m i) = Meter.group univ z.m (z.m i) := by
    ext j; simp only [Meter.group,mem_filter,mem_univ,true_and]
    exact Iff.of_eq (congrFun (s.classes p) j)
  rw [path,path,v,s.root_out p,s.names _ p]

end Path

end
end FastLDMI.Global.Finder
