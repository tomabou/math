import WLMI.ThreadBits.DelayPush
import WLMI.ThreadBits.Wide

/-! # The four fixed products of a checkpoint -/
noncomputable section
namespace WLMI.ThreadBits.Product
open WLMI.History WLMI.Height WLMI.Gauss WLMI.ProductBits
open WLMI.Twin (tree Link Value)
variable {K : Type} [Field K] [DecidableEq K] (C : Machine K)
    {a b c k l m n r s u t q h : ℕ}

set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def On (P : MM.Product K m n k t) (u q : ℕ) :=
  ∀ (A : Mat K m k) (B : Mat K k n), Table C.g A u ∨ Table C.g B u →
    Runs C q (tree P.program) (inputs C A B) (C.matrix (A*B))

theorem representation (P : MM.Product K m n k t)
    (hp : Twin.Program C.link
      (Twin.pair (Pending.mat C m k) (Pending.mat C k n)) (Pending.mat C m n) P.program P.program)
    (h : ∀ (A : Tab K m k) (B : Tab K k n),
      Table C.g (Matrix.of A) u ∨ Table C.g (Matrix.of B) u → Charged C q P A B) :
    On C P u q := fun A B hh => ⟨h A B hh,C.repr (p:=P) hp (A,B)⟩

theorem tile (P : MM.Product K m r k t) (b : ℕ) (X : Tab K m k) (Y : Tab K k (b*r))
    (hp : ∀ i, Charged C q P X (MM.block Y i)) :
    Charged C q (MM.tile P b) X Y := by
  unfold Charged
  apply C.seq
  · apply C.table
    intro i
    exact Runs.use _ (block C X Y i) (hp i)
  · exact C.free rfl

theorem strip (hr : 0 < r) (hn : r ≤ n) (hm : m ≤ s) (hk : k ≤ s)
    (hm' : m ≤ 1024*r) (hs : 0 < s)
    (P : MM.Product K m r k (t*r*s))
    (hp : ∀ A D, Table C.g (Matrix.of A) u ∨ Table C.g (Matrix.of D) u →
      Charged C q P A D)
    {X : Tab K m k} {Y : Tab K k n}
    (hf : Table C.g (Matrix.of X) u ∨ Table C.g (Matrix.of Y) u) :
    Charged C q (MM.strip hr hn hm hk hm' hs P) X Y := by
  unfold MM.strip
  generalize MM.chunks hr hn = hh
  cases hh
  apply pad C le_rfl (MM.chunks hr hn).1 le_rfl (MM.tile P (n/r+1)) X Y
  apply tile C
  intro i
  apply hp
  refine hf.imp (fun h => h.resize _ _) (fun h => ?_)
  exact (h.resize k ((n/r+1)*r)).select (fun j => finProdFinEquiv (i,j))

theorem of_scale (F : MM.Family a b c s) (H : MM.Areas a b c s) (hh : 0 < h)
    (hm : m ≤ h^a) (hn : n ≤ h^b) (hk : k ≤ h^c)
    {X : Tab K m k} {Y : Tab K k n}
    (hf : Table C.g (Matrix.of X) u ∨ Table C.g (Matrix.of Y) u) :
    Charged C (fee C F.rule h u) (F.ofScale H hh hm hn hk) X Y := by
  have he := Nat.le_pow_clog F.large h
  have hy (p : ℕ) : h^p ≤ (F.base^p)^(Nat.clog F.base h) := by
    rw [pow_right_comm]; exact Nat.pow_le_pow_left he p
  exact C.mono (family C F H _ (hm.trans (hy _)) (hn.trans (hy _)) (hk.trans (hy _)) X Y hf)
    (fee_mono C F.rule (Ordinary.depth_le F.large) le_rfl)

end WLMI.ThreadBits.Product
end
