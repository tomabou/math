import Rank2.Large.ContactPoint

/-! Assemble the compact nonvanishing problem on the reported set.
The right quotient is read from the same delayed table that stores
the pivot row basis. This is a rectangular extraction, once per
successful rank increment. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Site
open Matrix Finset Module Run Code Scheme Reporter LevelKernels Transfer Pencil

variable {d m a b h k s l n w H G v f q t N : ℕ} {I J K O : Type} [Field K] [DecidableEq K]
  [Fintype I] [Online.Address I] [Fintype J] [Online.Address J] [Fintype O] [Online.Address O] [DecidableEq I] [DecidableEq J]
  {g : Gauge K} {α : Site m I J} {x : Snapshot α K} {z : Fin d → K}
  {L : Matrix O (Line m) K} {Y : Cache.Data J (Line m) K s}
  {S : Finset (Fin m)} {r : MM.Product J (Line m) (Fin s)}

def Snapshot.prior (x : Snapshot α K) := advance x.C x.S

def before (k : Scheme n w H G) (α : Site m I J) (t : CompactIndex.Book S) :
    Code α.Frame (Mat (Line S.card) (Line S.card)) :=
  let f := orderedRow (B := coords S) t Subset.rfl
  (k.localAdvance (coords S) α.W α.base α.moved).seq (getRows f f)

omit [Fintype I] [Online.Address I] [DecidableEq I] [DecidableEq J] [Online.Address J] in
theorem before_ok (k : Scheme n w H G) (hx : x.Ready g h n)
    (hs : Fintype.card (Line S.card) ≤ n) :
    k.Done g h x.frame (before k α (CompactIndex.canonical S)) (localM S x.prior) 7 := by
  have ht : Fintype.card (coords S) ≤ n := by rw [Fintype.card_coe,coords_size,← line_size]; exact hs
  have hc : k.Done g h x.frame α.base x.C 0 := Done.start k ⟨rfl,le_rfl,le_rfl⟩ hx.base
  have hw : k.Done g h x.frame α.moved (sectionM x.S α.W) 0 :=
    Done.start k ⟨rfl,le_rfl,le_rfl⟩ hx.moved
  let f := compactRow (G := S) (B := coords S) Subset.rfl
  have hh := (advance_ok hc hw hx.support ht hx.w).take (f := f) (q := f) hs hs
  rw [show sectionM (advance x.C x.S) (coords S) = window (coords S) (coords S) (advance x.C x.S) from rfl,window_eq] at hh
  rw [localM_eq]
  exact hh

def terminal (s : ℕ) (t : CompactIndex.Book S) :
    Code (Cache.Tape J (Line m) s) (Mat (Line S.card) J) :=
  matrix fun i j => Cache.entry s j (t.outer i)

omit [Fintype I] [Online.Address I] [DecidableEq I] [Online.Address J] in
theorem terminal_ok (hl : Residual.Limits r g x.Rᵀ N b t l)
    (hy : Residual.Holds g N b x.Rᵀ x.N α.Z (space x.Rᵀ α.W) Y)
    (hs : Fintype.card (Line S.card) ≤ q) :
    Small g (Residual.scalarH N b) (axis K S*x.right) ∧
      Reads g (terminal s (CompactIndex.canonical S)) Y.tape (axis K S*x.right)
        (matCost q N (Cache.readCost s)) (Cache.readH N (Residual.storeH N b)) := by
  have he : x.right = (x.N*x.Rᵀ)ᵀ := by rw [Snapshot.right,Matrix.transpose_mul,Matrix.transpose_transpose]
  rw [he,axis_mul]
  refine ⟨(Residual.table_small hl hy.chart hy.span).transpose.submatrix _ _,?_⟩
  rw [← hy.table]
  refine Reads.weaken (w := matCost _ _ _) (H := Cache.readH N (Residual.storeH N b)) ?_
    (matCost_mono hs hl.rows le_rfl) le_rfl
  apply matrix_meets
  intro i j
  exact Cache.entry_meets hy.good hl.rows hl.cols hl.chunk j (label S i)

abbrev Payload (α : Site m I J) (d s : ℕ) (O : Type) :=
  Both (Mat O (Line m)) (Both (Point d) (Both α.Frame (Cache.Tape J (Line m) s)))

def payloadAt (k : Scheme n w H G) (α : Site m I J) (t : CompactIndex.Book S) :
    Code (α.Payload d s O) (Contact.Task d S.card O J) :=
  let frame : Code (α.Payload d s O) _ := Code.seq .snd (.seq .snd .fst)
  let cache : Code (α.Payload d s O) _ := Code.seq .snd (.seq .snd .snd)
  .pair (.pair (.seq .fst (getRows id t.outer)) (.pair (.seq .snd .fst)
    (.pair (.seq frame (bridgeCode k α t t)) (.seq cache (terminal s t)))))
    (.seq frame (before k α t))

def payload (k : Scheme n w H G) (α : Site m I J) (S : Finset (Fin m)) :
    Code (α.Payload d s O) (Contact.Task d S.card O J) :=
  (CompactIndex.compute S).route (payloadAt k α)

def payloadWork (n w N s f : ℕ) :=
  matCost f n 4 + 30*w + matCost n N (Cache.readCost s)

def payloadHeight (n H G b h N : ℕ) :=
  h + roof n H G h 22 + Cache.readH N (Residual.storeH N b) + Residual.scalarH N b

set_option maxHeartbeats 600000 in
omit [Online.Address O] in
theorem payload_ok (k : Scheme n w H G) (hx : x.Ready g h n)
    (hl : Residual.Limits r g x.Rᵀ N b t l)
    (hy : Residual.Holds g N b x.Rᵀ x.N α.Z (space x.Rᵀ α.W) Y)
    (he : Small g h L) (hs : Fintype.card (Line S.card) ≤ q) (hn : q ≤ n)
    (hf : Fintype.card O ≤ f) (z : Fin d → K) :
    let h' := payloadHeight n H G b h N
    Small g h' (L * (axis K S)ᵀ) ∧ Small g h' (localM S x.center) ∧
    Small g h' (localM S x.prior) ∧ Small g h' (axis K S*x.right) ∧
    Meets ((payload k α S).run (height g) (L,z,x.frame,Y.tape))
      ((L * (axis K S)ᵀ,z,localM S x.center,axis K S*x.right),localM S x.prior)
      (payloadWork q w N s f) h' := by
  let W := Payload α d s O
  let y : W K := (L,z,x.frame,Y.tape)
  have h₁ : Reads g (Code.fst : Code W _) y L 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have h₂ : Meets ((Code.seq .snd .fst : Code W _).run (height g) y) z 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have h₃ : Meets ((Code.seq .snd (.seq .snd .fst) : Code W _).run (height g) y) x.frame 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have h₄ : Meets ((Code.seq .snd (.seq .snd .snd) : Code W _).run (height g) y) Y.tape 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hc := bridge_ok k hx (hs.trans hn) (hs.trans hn)
  have hd := before_ok k hx (hs.trans hn)
  obtain ⟨hr,h₅⟩ := terminal_ok hl hy hs
  have ha := seq_meets h₁ (rectangular_take g L id (label S))
  have ht := pair_meets (pair_meets ha (pair_meets h₂
    (pair_meets (seq_meets h₃ hc.expr.1) (seq_meets h₄ h₅)))) (seq_meets h₃ hd.expr.1)
  have hh := roof_mono n H G h (show 7 ≤ 22 by decide)
  have hw := matCost_mono hf hs (le_refl 4)
  have h₆ := CompactIndex.compute_ok S (height g) (W := W) y
  have h₇ := h₆.route (f := payloadAt k α) ht
  have h₈ := CompactIndex.fee_le (hs.trans hn)
  have h₉ := k.area
  dsimp only [payloadHeight]
  rw [mul_axis]
  exact ⟨(he.submatrix _ _).mono (by omega),hc.expr.2.mono (by omega),
    hd.expr.2.mono (by omega),hr.mono (by omega),h₇.weaken
      (by unfold payloadWork; omega) (by omega)⟩

end Rank2.Large.Site
