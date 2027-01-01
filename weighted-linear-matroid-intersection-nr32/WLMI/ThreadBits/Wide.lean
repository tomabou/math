import WLMI.ThreadBits.Products

/-! # All blocks, including the last padded block of a wide product -/
noncomputable section
namespace WLMI.ThreadBits.Product
open WLMI.Twin (tree)
open WLMI.Height WLMI.ProductBits
variable {K : Type} [Field K] [DecidableEq K] (C : Machine K)
variable {k m n a b c d G u h t q r s R : ℕ}

theorem block (X : Tab K m k) (Y : Tab K k (b*r)) (l : Fin b) :
    Runs C q (tree (MM.blockCode (K:=K) (m:=m) (k:=k) (b:=b) (r:=r)).program)
      (.prod (inputs C X Y) (.nat l.val)) (inputs C X (MM.block Y l)) :=
  ⟨C.free rfl,
    C.repr (p:=MM.blockCode (r:=r))
      (Twin.Proofs.WLMI.MM.blockCode C.link) ((X,Y),l)⟩

theorem batch (P : MM.Product K r r r t) (b : ℕ) (X : Tab K r r) (Y : Tab K r (b*r))
    (hp : ∀ i, Charged C q P X (MM.block Y i)) :
    Charged C q (MM.batch P b) X Y := by
  unfold Charged
  apply C.seq
  · apply C.table
    intro i
    exact Runs.use _ (block C X Y i) (hp i)
  · exact C.free rfl

theorem chunks (P : MM.Product K r r r t) (hr : 0 < r) (hn : r ≤ n)
    (hp : ∀ A D, Table C.g (Matrix.of A) u ∨ Table C.g (Matrix.of D) u →
      Charged C q P A D)
    {X : Tab K r r} {Y : Tab K r n}
    (hf : Table C.g (Matrix.of X) u ∨ Table C.g (Matrix.of Y) u) :
    Charged C q (MM.padProduct le_rfl (MM.chunks hr hn).1 le_rfl (MM.batch P (n/r+1))) X Y := by
  apply pad C
  apply batch C
  intro i
  apply hp
  refine hf.imp (fun h => h.resize _ _) (fun h => ?_)
  exact (h.resize r ((n/r+1)*r)).select (fun j => finProdFinEquiv (i,j))

theorem wide (F : MM.Square) (hr : 0 < r) (hn : r ≤ n)
    {X : Tab K r r} {Y : Tab K r n}
    (hf : Table C.g (Matrix.of X) u ∨ Table C.g (Matrix.of Y) u) :
    Charged C (fee C F.rule r u) (MM.wide F hr hn) X Y := by
  unfold MM.wide
  generalize MM.chunks hr hn = h
  cases h
  exact chunks C (MM.square F hr le_rfl le_rfl le_rfl) hr hn
    (fun _ _ => square C F hr le_rfl le_rfl le_rfl) hf

theorem fast (F : MM.Family a a a (a+a+d)) (ha : 0 < a) (hr : 0 < r) (hn : r ≤ n)
    {X : Tab K r r} {Y : Tab K r n}
    (hf : Table C.g (Matrix.of X) u ∨ Table C.g (Matrix.of Y) u) :
    Charged C (fee C F.rule r u) (Fast.wide (Gauss.scheme F ha (2*r)) hr hn) X Y := by
  unfold Fast.wide
  generalize MM.chunks hr hn = h
  cases h
  exact chunks C ((Gauss.scheme F ha (2*r)).products r hr (by omega)) hr hn
    (fun _ _ => scheme C F ha (2*r) hr (by omega)) hf

end WLMI.ThreadBits.Product
