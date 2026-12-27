import WLMI.ThreadBits.Types
import WLMI.Blocking.MenuAccount

/-! # Interface for the two orientations of the mixed matrix product -/
noncomputable section
namespace WLMI.ThreadBits.Mixed
open WLMI.Height WLMI.History
open WLMI.Twin (tree world)
variable {K : Type} [Field K] [DecidableEq K]
    {l m n w t j b u v H χ : ℕ} {C : Machine K} {α : Weave.Good K l}

def Ready (C : Machine K) (α : Weave.Good K l) (b j : ℕ) (P : Weave.Product K l m n w t) :=
  ∀ (X : Tab K m n) (Y : Tab K n w), Table C.g (Matrix.of X) b → Table C.g (Matrix.of Y) b →
    C.safe j (tree P.code.program)
      (.prod ((Shape.letters C l).repr α.val) (.prod (C.matrix X) (C.matrix Y)))

def Stock (C : Machine K) (α : Weave.Good K l) (b j : ℕ) (W : Menu.Stock l H χ) :=
  ∀ {m n w : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hw : 1 ≤ w) (hm' : m ≤ 2^H)
      (hn' : n ≤ 2^H) (ht : w^200 ≤ m^93) (hs : w^2 ≤ n),
    Ready C α b j ((W.get hm hn hw hm' hn' ht hs).1.get (world K)) ∧
    Ready C α b j ((W.get hm hn hw hm' hn' ht hs).2.get (world K))

theorem Ready.limit {P : Weave.Product K l m n w t} (hp : Ready C α b j P) (h : t ≤ u) :
    Ready C α b j (P.limit h) := hp

theorem Ready.mono {P : Weave.Product K l m n w t} (hp : Ready C α b j P) (hu : u ≤ b)
    (hv : j ≤ v) : Ready C α u v P := by
  have up {m n} {A : Tab K m n} (h : Table C.g (Matrix.of A) u) : Table C.g (Matrix.of A) b := by
    obtain ⟨e,he,hd,ha⟩ := h
    exact ⟨e,he,C.g.mono hu hd,fun i j => C.g.mono hu (ha i j)⟩
  exact fun X Y hx hy => C.mono (hp X Y (up hx) (up hy)) hv

theorem Stock.mono {W : Menu.Stock l H χ} (h : Stock C α b j W) (hu : u ≤ b)
    (hv : j ≤ v) : Stock C α u v W := by
  intro m n w hm hn hw hm' hn' ht hs
  obtain ⟨f,g⟩ := h hm hn hw hm' hn' ht hs
  exact ⟨f.mono hu hv,g.mono hu hv⟩

end WLMI.ThreadBits.Mixed
end
