import NR53.TieLabFrontMetric
import NR53.TightSheet

/-! Build the original sheet using agreement on ordinary columns only. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched

namespace Tight
open Matrix Finset Skew Phys Phase
open Phys.Roll hiding Addr cell Format
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ}
variable {V : Type} {r p : ℕ} {A : Mat F r p} {w : Fin p → ℤ} {J : Selection p}
    {f : Bands.Level.Print.File F} {Z : Table F p f.1 V} {loc : V → Roll.Addr}
open Phys.Bands.Level.Print hiding File arm
variable {P : Input F} {y : Mem Bool} {v : Branched.Addr}
  {z : Depot F} {h : ℕ} {D : Mat F (P.rows+h+h) (P.pairs+h)}
  {w₀ : Fin P.pairs → ℤ} {a₀ : Fin (P.pairs+h) × Bool ≃ Fin n}

set_option maxHeartbeats 1200000 in
theorem front_sheet {W : Fin (P.pairs+h) → ℤ}
    (agree : ∀ i : Fin P.pairs, W (i.castAdd h) = w₀ i)
    (q : CompletePairs P.matrix (P.decode y)) (ex : Extension P.matrix D)
    (b : Terminal.Compact D W (Extra.encode (P.decode y) univ) z v a₀)
    (p : Rounds.Summed z) :
    NR53.Sheet P.matrix w₀ (P.decode y) (toBundle P y v z).a (toBundle P y v z).d := by
  obtain ⟨o⟩ := Reprice.sorted q
  have u := Roll.ordering q o
  obtain ⟨g,m⟩ := u.lines
  obtain ⟨E,V,_,_,_,T,L,G,root,H,reg,tr,valid,labels,_,read⟩ := b.data
  let x := Branched.start z 0
  have c : Exact x T L G root H :=
    ⟨b.ready,fun i => p i.val (i.isLt.trans_eq b.ready.dim.symm),reg,tr,valid,labels⟩
  obtain ⟨d,t⟩ := c.listed
  let Z := (book x T).read a₀ (Bands.Level.Print.order d)
  let l := Bands.Level.Print.address x T G
  have r := read _ (Bands.Level.Print.order d)
  let a := Phys.axisMap o
  let M := (Roll.labels P y,Terminal.translate P.pairs (Roll.labels P y) v)
  have e := Terminal.front_metric agree ex r
  have k : Reads M (file x) (Terminal.smaller Z) (l ∘ Terminal.embed Z) a := by
    refine ⟨?_,c.extra t a₀,fun i => c.toll _,fun i => c.len t a₀ i (r.fits.raised i),
      fun j i => c.cut t a₀ j _,fun i j => c.value _ _⟩
    rintro ⟨i,w⟩
    change l (Z.names.first (Terminal.liftPair h (i,w))) =
      ordinary (Terminal.translate _ _ _ (Phys.axisMap o (i,w)).val)
    rw [Terminal.back u]
    exact (legAt a₀ (Terminal.liftPair h (i,w))).trans
      (congrArg ordinary (b.names (i.castAdd h) w).symm)
  let f := file x
  change NR53.Sheet P.matrix w₀ (P.decode y)
    (asMat (P.rows+f.1+f.1) (P.pairs+f.1) (tableOut P.rows P.pairs M f))
    (readTree (P.rows+f.1+f.1) (treeOut P.rows M f))
  rw [k.matrix m u,k.dual m]
  exact e.sheet q g

end Tight

end NR53.Branched
