import WLMI.ProductBits.Validated
import WLMI.ProductBits.Suffix

/-!
# Application of the generated products

For every alphabet the actual run of the generated product returns an
entry of the bounded output table. The joint bound for the arithmetic
of the application is independent of the validation predicate. With
validation, `valid_left` and `valid_right` give the sharper bounds for
subsequent use.
-/
noncomputable section
namespace WLMI.ProductBits
open WLMI.PivotBits WLMI.Height WLMI.Design WLMI.Design.Power
open WLMI.Flag (Alphabet)
variable {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
    {l m n k w P a b c d q t u s : ℕ}

theorem generated_left (F : Factory) (hp : 0 < P) (hl : 0 < l)
    (h : F.Qualified t d P m n w q hl) (s : Alphabet K l)
    {X : Tab K m n} {Y : Tab K n w}
    (ha : RecipeHeight g (F.find t hl s) a)
    (hx : Table g (Matrix.of X) b) (hy : Table g (Matrix.of Y) c) :
    let p := F.find t hl s
    let B := leftCost g (F.N t) P (F.depth t) d a b c
    Joint g (LeftTrace (F.Npos t) hp (F.target t) d (F.depth t)
      (copies q m p.1.1 d) (copies q n p.1.2.1 d) p X Y) B ∧
    Table g (Matrix.of (((F.productLeft hp hl h).code.program.run (s,X,Y)).1)) B := by
  dsimp only
  rw [((F.productLeft hp hl h).code.spec (s,X,Y)).1]
  exact ⟨left_height _ _ _ _ _ _ _ ha hx hy,calcLeft_height _ _ _ _ _ _ _ ha hx hy⟩

theorem generated_right (F : Factory) (hp : 0 < P) (hl : 0 < l)
    (h : F.Qualified t d P m n w q hl) (s : Alphabet K l)
    {X : Tab K m w} {Y : Tab K w n}
    (ha : RecipeHeight g (F.find t hl s) a)
    (hx : Table g (Matrix.of X) b) (hy : Table g (Matrix.of Y) c) :
    let p := F.find t hl s
    let B := rightCost g (F.N t) (F.depth t) d a b c
    Joint g (RightTrace (F.Npos t) hp (F.target t) d (F.depth t)
      (copies q m p.1.1 d) (copies q n p.1.2.1 d) p X Y) B ∧
    Table g (Matrix.of (((F.productRight hp hl h).code.program.run (s,X,Y)).1)) B := by
  dsimp only
  rw [((F.productRight hp hl h).code.spec (s,X,Y)).1]
  exact ⟨right_height _ _ _ _ _ _ _ ha hx hy,calcRight_height _ _ _ _ _ _ _ ha hx hy⟩

namespace Fixed
open WLMI.MM

theorem family (F : Family a b c s) (area : Areas a b c s) (h : ℕ)
    (hm : m ≤ (F.base^a)^h) (hn : n ≤ (F.base^b)^h) (hk : k ≤ (F.base^c)^h)
    {X : Tab K m k} {Y : Tab K k n}
    (hx : Table g (Matrix.of X) u) (hy : Table g (Matrix.of Y) u) :
    Joint g (During F.rule h
      (MM.resize ((F.base^a)^h) ((F.base^c)^h) X)
      (MM.resize ((F.base^c)^h) ((F.base^b)^h) Y))
      (bill g (size F.rule) u ((h+1)*rate F.rule) ((F.base^c)^h+1+F.terms)) ∧
    Table g (Matrix.of (((F.product area h hm hn hk).program.run (X,Y)).1))
      (u+u+g.loss+k) := by
  refine ⟨padded F h hx hy,?_⟩
  rw [((F.product area h hm hn hk).spec (X,Y)).1]
  have ha := product hx hy
  rw [Fintype.card_fin] at ha
  exact ha

end Fixed
end WLMI.ProductBits
