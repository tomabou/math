import WLMI.ThreadBits.Wide
import WLMI.Height.TotalStart

/-! # Transposed and inner-dimension batches with the threaded machine -/
noncomputable section
namespace WLMI.ThreadBits.Product
open WLMI.History WLMI.Model WLMI.Height
open WLMI.Twin (tree)
open Matrix
open WLMI.Gauss (Mat)
variable {K : Type} [Field K] [DecidableEq K] (C : Machine K)
variable {b n m r k t q a d u : ℕ}

theorem transpose (A : Mat K m n) :
    Runs C q (tree (Gauss.turnCode (K:=K) (m:=m) (n:=n)).program)
      (C.matrix A) (C.matrix Aᵀ) :=
  ⟨C.free rfl,C.repr (p:=Gauss.turnCode) (Twin.Proofs.WLMI.Gauss.turnCode C.link) A⟩

theorem tall (P : MM.Product K m n k t) (X : Mat K n k) (Y : Mat K k m)
    (hp : Charged C q P Yᵀ Xᵀ) : Charged C q (Gauss.tall P) X Y := by
  unfold Charged
  apply C.seq
  · apply Runs.use (inputs C Yᵀ Xᵀ)
    · apply Runs.pair
      · apply Runs.seq (y:=C.matrix Y)
        · exact ⟨C.free rfl,C.out_snd _⟩
        · exact transpose C Y
      · apply Runs.seq (y:=C.matrix X)
        · exact ⟨C.free rfl,C.out_fst _⟩
        · exact transpose C X
    · exact hp
  · exact C.free rfl

theorem inside (P : MM.Product K r r r t) (b : ℕ)
    (X : Tab K r (b*r)) (Y : Tab K (b*r) r)
    (hp : ∀ i, Charged C q P (MM.block X i) (MM.slice Y i)) :
    Charged C q (MM.insideBatch P b) X Y := by
  unfold Charged
  apply C.seq
  · apply C.table; intro i
    apply Runs.use (inputs C (MM.block X i) (MM.slice Y i))
    · exact ⟨C.free rfl,C.repr (p:=MM.sliceCode)
        (Twin.Proofs.WLMI.MM.sliceCode C.link) ((X,Y),i)⟩
    · exact hp i
  · exact C.free rfl

theorem sandwich (F : MM.Family a a a (a+a+d)) (ha : 0 < a) (hr : 0 < r) (hn : r ≤ n)
    {X : Tab K r n} {Y : Tab K n r}
    (hf : Table C.g (Matrix.of X) u ∨ Table C.g (Matrix.of Y) u) :
    Charged C (fee C F.rule r u) (MM.sandwich (Gauss.scheme F ha (2*r)) hr hn) X Y := by
  unfold MM.sandwich
  generalize MM.chunks hr hn = h
  cases h
  apply pad C le_rfl le_rfl (MM.chunks hr hn).1 (MM.insideBatch
    ((Gauss.scheme F ha (2*r)).products r hr (by omega)) (n/r+1)) X Y
  apply inside C
  intro i
  apply scheme C F ha (2*r) hr (by omega)
  refine hf.imp (fun h => ?_) (fun h => ?_)
  · exact (h.resize r ((n/r+1)*r)).select (fun j => finProdFinEquiv (i,j))
  · exact ((h.resize ((n/r+1)*r) r).transpose.select
      (fun j => finProdFinEquiv (i,j))).transpose

end WLMI.ThreadBits.Product
