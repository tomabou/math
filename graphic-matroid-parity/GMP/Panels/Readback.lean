import GMP.Panels.Menu

/-!
# The executable panel pass on a finite cofactor menu

The endpoint, its release count, regularity, true distance and bound
on the number of local comparisons are obtained from the same capped
sweep. No wiring or terminal certificate is an input to this theorem.
-/

namespace GMP.Panels.Menu

open UMP UMP.HI UMP.HI.Face.Stair UMP.HI.Face.Stair.Layout UMP.Shell.Chain
open UMP.Augment UMP.Dictionary Matrix Finset Program GMP.Certificate
open scoped symmDiff

variable {I E : Type} [DecidableEq I] [Fintype I] {n r m k : ℕ} {L start : I → ℕ}
  {menu : Face.Stair.Menu I m} {g : Fin m → I} {B : Face.Stair.Table I E Bit r}
  {x : I → Selection m → E} {Z D : Finset (Fin r)}
  {A : PairMatrix Bit r m} {s : Selection m} {hZ : Completed A s Z}
  {ds : List ℕ} [AddCommGroup E] [Module Bit E]

def changes (T : Physical (Layout.Index L menu) (Fin r) k) (c : Code (Cell L menu r) n ds)
    (ps : List (Pick n ds)) : Selection m :=
  decodeSupport (Subtype.val : ↥(T.records c ps) → Layout.Index L menu)

def remain (T : Physical (Layout.Index L menu) (Fin r) k) (c : Code (Cell L menu r) n ds)
    (ps : List (Pick n ds)) (Z : Finset (Fin r)) : Finset (Fin r) :=
  Z \ T.spent c ps

/-- A direct determinant check at the support decoded by the selected records. -/
theorem readback (ok : Genuine g L menu) (nd : ∀ i j, (menu i j).Nodup)
    (contract : Contracts B g x hZ k) (law : Law B) (span : ∀ i, start i + L i ≤ 2*k+1)
    (tight : Complementary (2*k+1) (stage start (2*k+1)) B)
    (c : Code (Cell L menu r) n ds) (ps : List (Pick n ds)) :
    let T := physical B x L menu Z law span tight
    Code.Legal T.board c ps →
      Exchange hZ (s ∆ changes T c ps) (remain T c ps Z) ps.length (2*k+1) := by
  intro T legal
  let q := (Subtype.val : ↥(T.records c ps) → Layout.Index L menu)
  let W := remain T c ps Z
  have stock : T.spent c ps ⊆ Z :=
    fun z hz => of_decide_eq_true (Physical.initial legal z hz)
  have sub : W ⊆ Z := sdiff_subset
  have used : Z \ W = T.spent c ps := Finset.sdiff_sdiff_eq_self stock
  have release : (Z \ W).card = 2*ps.length := by rw [used,Physical.sources legal]
  have reg := Physical.regular legal
  obtain ⟨_,cnt,nz⟩ := decode (x := x) (D := T.spent c ps) q ok nd law reg
  rw [Fintype.card_coe,Physical.volume legal] at cnt
  let Q := changes T c ps
  have hp : PivotOK hZ (s ∆ Q) W := by
    apply (contract _ W sub release Q cnt _ rfl).mpr
    rw [used]
    exact nz
  have hc := ((pivot_iff hZ).mp hp).2
  apply Exchange.of_tight hZ hc sub
  refine ⟨hc.independent,?_,?_⟩
  · have := hZ.2
    have := hc.2
    have := card_le_card sub
    rw [card_sdiff_of_subset sub] at release
    change (s ∆ Q).card = s.card + ps.length
    omega
  · rw [← volume_delta g,symmDiff_symmDiff_cancel_left,volume]
    exact cnt


/-- The cap and the actual input menu are arbitrary. The estimate counts
individual attempts, which use boundedly many pending-row searches. -/
theorem pass (ok : Genuine g L menu) (nd : ∀ i j, (menu i j).Nodup)
    (contract : Contracts B g x hZ k) (law : Law B) (span : ∀ i, start i + L i ≤ 2*k+1)
    (tight : Complementary (2*k+1) (stage start (2*k+1)) B)
    (c : Code (Cell L menu r) n ds) (names : Code.Exact (height start (2*k+1)) n ds c)
    (depth : ds.length = k+1) (cap : ℕ) :
    let T := physical B x L menu Z law span tight
    let b := run n ds (Code.form T.board n ds c) (Code.queries T.board c) cap
    Exchange hZ (s ∆ changes T c b.chosen) (remain T c b.chosen Z) b.chosen.length (2*k+1) ∧
      b.chosen.length ≤ cap ∧
      b.attempts ≤ 4*(n + ds.sum) + b.chosen.length * (k+1) := by
  intro T b
  have legal := Code.run_legal (B := T.board) names depth cap
  have h := run_spec n ds (Code.form T.board n ds c) (Code.queries T.board c) cap
  refine ⟨readback ok nd contract law span tight c b.chosen legal,h.2.1,?_⟩
  rw [← depth]
  exact h.2.2.1

end GMP.Panels.Menu
