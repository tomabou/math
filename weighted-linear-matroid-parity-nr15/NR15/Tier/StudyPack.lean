import NR15.Tier.StudyReport
import NR15.Chart.Sheet

/-! The packed certificate of the next digit is a quotient of
the very same graph used by the reset replay. This does not
depend on selecting a canonical completion of the input basis. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Study
open NR53 NR53.Phys NR53.Skew NR53.Front Matrix Finset Classical
open NR53.Branched NR53.Branched.Terminal NR15.Digit
open NR15.Trace NR53.Phys.Bands NR53.Phys.Bands.Level
open Phys.Roll hiding Addr cell Format
open NR53.Branched.Tight NR53.Phase
open Phys.Bands.Level.Print hiding File arm
variable {F : Type} [Field F] [DecidableEq F] {r p h n : ℕ}
variable {P : Input F} {y : Mem Bool} {v : Branched.Addr}
  {z : Depot F} {Y : Mat F (P.rows+h+h) (P.pairs+h)}
  {a₀ : Chart.Axis (P.pairs+h) ≃ Fin n}
  {W : Fin (P.pairs+h) → ℤ}
  {E V : Type} [Fintype E] [Fintype V] [DecidableEq V]
  {T : Phys.Board F (Fin n) E V} {D : Trail V} {g : E → Bands.Key n}
  {M : Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) F}
  {root : Fin n → Fin n} {B : Matrix (Fin n) (Fin n) F}

theorem portion {b : ℕ} {Z : Table F (p+h) b V} {H : Chart.Form F (p+h)}
    (q : PortGraph Z.names Z.mat H) :
    PortGraph (Terminal.smaller Z).names (Terminal.smaller Z).mat
      (H.submatrix (Chart.up h) (Chart.up h)) := by
  exact q.restrict (Terminal.embed_injective Z) (closed p h).inj (fun _ => rfl) (fun _ _ => rfl)

set_option maxHeartbeats 1500000 in
theorem transfer (q : CompletePairs P.matrix (P.decode y)) (ex : Extension P.matrix Y)
    (names : ∀ (i : Fin (P.pairs+h)) b, Terminal.name v i.val b = (a₀ (i,b)).val)
    (c : Print.Exact (board z) T D g root M)
    (u : PortGraph (book (board z) T).names (book (board z) T).mat B)
    (m : ∀ l (d : Fin l ≃ Option E),
      ((book (board z) T).read a₀ d).Interior
        (D.extend (T.dark (evalAt n (board z).1.1.1.2)) 1) Y
        (Extra.encode (P.decode y) univ) W) :
    let Z := Branched.Tight.toBundle P y v z
    let C := (B.submatrix a₀ a₀).submatrix (Chart.up (p:=P.pairs) h) (Chart.up h)
    NR53.Sheet P.matrix (fun i => W (i.castAdd h)) (P.decode y) Z.a Z.d ∧
      Chart.Quotient Z.a (P.decode y) C := by
  obtain ⟨o⟩ := Reprice.sorted q
  have v₀ := Roll.ordering q o
  obtain ⟨k,l⟩ := v₀.lines
  let x := board z
  obtain ⟨d,t⟩ := c.listed
  let Z := (book x T).read a₀ (Print.order d)
  let L := Print.address x T g
  have r := m _ (Print.order d)
  let a := Phys.axisMap o
  let H := (Roll.labels P y,Terminal.translate P.pairs (Roll.labels P y) v)
  have e := Terminal.front_metric (w:=fun i => W (i.castAdd h)) (fun _ => rfl) ex r
  have w : Reads H (file x) (Terminal.smaller Z) (L ∘ Terminal.embed Z) a := by
    refine ⟨?_,c.extra t a₀,fun i => c.toll _,fun i => c.len t a₀ i (r.fits.raised i),
      fun j i => c.cut t a₀ j _,fun i j => c.value _ _⟩
    rintro ⟨i,b⟩
    change L (Z.names.first (Terminal.liftPair h (i,b))) =
      ordinary (Terminal.translate _ _ _ (Phys.axisMap o (i,b)).val)
    rw [Terminal.back v₀]
    exact (legAt a₀ (Terminal.liftPair h (i,b))).trans
      (congrArg ordinary (names (i.castAdd h) b).symm)
  let f := file x
  let C := (B.submatrix a₀ a₀).submatrix (Chart.up (p:=P.pairs) h) (Chart.up h)
  let A := asMat (P.rows+f.1+f.1) (P.pairs+f.1) (tableOut P.rows P.pairs H f)
  change NR53.Sheet P.matrix _ (P.decode y) A (readTree (P.rows+f.1+f.1) (treeOut P.rows H f)) ∧
    Chart.Quotient A (P.decode y) C
  unfold A
  rw [w.matrix l v₀,w.dual l]
  exact ⟨e.sheet q k,Chart.from_book e (portion (Z:=Z) (u.read a₀ (Print.order d))) k⟩

end NR15.Tier.Study
