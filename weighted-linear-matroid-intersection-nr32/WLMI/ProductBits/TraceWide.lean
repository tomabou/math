import WLMI.ProductBits.TraceProducts

/-! # All blocks, including the last padded block of a wide product -/
noncomputable section
namespace WLMI.ProductBits.Ordinary
open WLMI.Twin (tree)
open WLMI.Height WLMI.PivotBits.TraceCheck
variable {k m n a b c d G u h t q r s R : ℕ}

theorem block (X : Tab ℚ m k) (Y : Tab ℚ k (b*r)) (l : Fin b) :
    Feeds q (tree (MM.blockCode (K:=ℚ) (m:=m) (k:=k) (b:=b) (r:=r)).program)
      (.prod (inputs X Y) (.nat l.val)) (inputs X (MM.block Y l)) :=
  ⟨free rfl,
    PivotBits.TraceCheck.repr (p:=MM.blockCode (r:=r))
      (Twin.Proofs.WLMI.MM.blockCode (Twin.base (@Eq ℚ))) ((X,Y),l)⟩

theorem batch (P : MM.Product ℚ r r r t) (b : ℕ) (X : Tab ℚ r r) (Y : Tab ℚ r (b*r))
    (hp : ∀ i, Charged q P X (MM.block Y i)) :
    Charged q (MM.batch P b) X Y := by
  unfold Charged
  apply seq
  · apply table
    intro i
    exact Feeds.use _ (block X Y i) (hp i)
  · exact free rfl

theorem chunks (P : MM.Product ℚ r r r t) (hr : 0 < r) (hn : r ≤ n)
    (hp : ∀ A D, Table rational (Matrix.of A) u ∨ Table rational (Matrix.of D) u →
      Charged q P A D)
    {X : Tab ℚ r r} {Y : Tab ℚ r n}
    (hf : Table rational (Matrix.of X) u ∨ Table rational (Matrix.of Y) u) :
    Charged q (MM.padProduct le_rfl (MM.chunks hr hn).1 le_rfl (MM.batch P (n/r+1))) X Y := by
  apply pad
  apply batch
  intro i
  apply hp
  refine hf.imp (fun h => h.resize _ _) (fun h => ?_)
  exact (h.resize r ((n/r+1)*r)).select (fun j => finProdFinEquiv (i,j))

theorem wide (F : MM.Square) (hr : 0 < r) (hn : r ≤ n)
    {X : Tab ℚ r r} {Y : Tab ℚ r n}
    (hf : Table rational (Matrix.of X) u ∨ Table rational (Matrix.of Y) u) :
    Charged (fee F.rule r u) (MM.wide F hr hn) X Y := by
  unfold MM.wide
  generalize MM.chunks hr hn = h
  cases h
  exact chunks (MM.square F hr le_rfl le_rfl le_rfl) hr hn
    (fun _ _ => square_one F hr le_rfl le_rfl le_rfl) hf

theorem fast (F : MM.Family a a a (a+a+d)) (ha : 0 < a) (hr : 0 < r) (hn : r ≤ n)
    {X : Tab ℚ r r} {Y : Tab ℚ r n}
    (hf : Table rational (Matrix.of X) u ∨ Table rational (Matrix.of Y) u) :
    Charged (fee F.rule r u) (Fast.wide (Gauss.scheme F ha (2*r)) hr hn) X Y := by
  unfold Fast.wide
  generalize MM.chunks hr hn = h
  cases h
  exact chunks ((Gauss.scheme F ha (2*r)).products r hr (by omega)) hr hn
    (fun _ _ => scheme F ha (2*r) hr (by omega)) hf

end WLMI.ProductBits.Ordinary
