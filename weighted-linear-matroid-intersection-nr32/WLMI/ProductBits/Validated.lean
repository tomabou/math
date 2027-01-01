import WLMI.ProductBits.Thin
import WLMI.Products.SemiUniform
import WLMI.PivotBits.Guard

/-!
# What a validated formula guarantees on an arbitrary alphabet

The original factory only promises a valid output on distinct letters.
Given the actual validation test, distinctness is unnecessary for either
orientation, for the exact output bound, or for the two panel flushes.
-/
noncomputable section
namespace WLMI.ProductBits
open WLMI.PivotBits WLMI.Height WLMI.Design WLMI.Design.Power
open WLMI.Flag (Alphabet)
variable {K : Type} [Field K] {J d T m n w N R z i j a b c l P τ : ℕ}
    {g : Gauge K} {hn : 0 < N} {p : Recipe K N}

theorem valid_prepared (F : Factory) (e : F.Scale d T) (hw : 1 ≤ w)
    (hw₁ : w^200 ≤ m^93) (hw₂ : w^2 ≤ n) (h : F.radius d T w ≤ 2*J)
    {p : Recipe K (F.N (F.radius d T w))}
    (hv : Design.Valid (F.Npos (F.radius d T w)) (F.bounds (F.radius d T w)) p) :
    let t := F.radius d T w
    let q := Factory.stretch d t
    Prepared (F.Npos t) (F.volume d T J m n) m n w (F.target t) d (F.depth t)
      (copies q m p.1.1 d) (copies q n p.1.2.1 d) p := by
  let t := F.radius d T w
  have ht : T ≤ t := Nat.le_add_right ..
  obtain ⟨f,hs₁,hs₂⟩ := hv
  obtain ⟨hz,hzx,hzy,hx,hy,hxy,hyz,hxz,ha,he,hr⟩ := f
  have xp := hz.trans hzx
  have yp := hz.trans hzy
  have ex := F.expanded e hw F.rate.2.1 (by decide) hw₁ xp hx
  have ey := F.expanded (r:=2) (s:=1) (a:=F.b) e hw
    (by simpa using F.rate.2.2) (by decide) (by simpa using hw₂) yp hy
  have hh₀ : F.N t ≤ Factory.stretch d t := by have := e.fits t ht; omega
  have hh : p.1.2.2 ≤ Factory.stretch d t := he.trans hh₀
  refine ⟨xp,yp,(Nat.mul_pos xp yp).trans_le hxy,he,hr,ex.1,ey.1,
    Weave.Tile.enough F.rate.1 e.positive w T,hh.trans (Nat.le_add_right ..),
    hh.trans (Nat.le_add_right ..),?_,hs₁,hxy,hyz,hxz,hs₂⟩
  exact F.occupied h ha ex.2 ey.2

variable [DecidableEq K]

/-- The internal and external bounds have different roles. Only the ordinary
dot-product bound is propagated after the validation gate. -/
theorem valid_left (hp : 0 < P) (e : Prepared hn P m n w z d R i j p)
    {X : Tab K m n} {Y : Tab K n w} (ha : RecipeHeight g p a)
    (hx : Table g (Matrix.of X) b) (hy : Table g (Matrix.of Y) c) :
    Joint g (LeftTrace hn hp z d R i j p X Y) (leftCost g N P R d a b c) ∧
    Table g (Matrix.of (calcLeft hn hp z d R i j p X Y)) (b+c+g.loss+n) := by
  refine ⟨left_height hn hp z d R i j ha hx hy,?_⟩
  rw [calcLeft_eq hn hp e]
  have h := product hx hy
  rw [Fintype.card_fin] at h
  exact h

theorem valid_right (hp : 0 < P) (e : Prepared hn P m n w z d R i j p)
    {X : Tab K m w} {Y : Tab K w n} (ha : RecipeHeight g p a)
    (hx : Table g (Matrix.of X) b) (hy : Table g (Matrix.of Y) c) :
    Joint g (RightTrace hn hp z d R i j p X Y) (rightCost g N R d a b c) ∧
    Table g (Matrix.of (calcRight hn hp z d R i j p X Y)) (b+c+g.loss+w) := by
  refine ⟨right_height hn hp z d R i j ha hx hy,?_⟩
  rw [calcRight_eq hn hp e]
  have h := product hx hy
  rw [Fintype.card_fin] at h
  exact h

def ExactAt (U : Weave.Product K l m n w τ) (s : Alphabet K l) :=
  ∀ X Y, U.call (s,X,Y) = MM.mul X Y

theorem limit_exact {U : Weave.Product K l m n w τ} {s : Alphabet K l}
    (h : ExactAt U s) (hv : τ ≤ N) : ExactAt (U.limit hv) s := h

/-- This uses the specific generated products, with any result of the
formula search that passes the mathematical validation. -/
theorem validated (F : Factory) (e : F.Scale d T) (hw : 1 ≤ w)
    (hw₁ : w^200 ≤ m^93) (hw₂ : w^2 ≤ n) (h : F.radius d T w ≤ 2*J)
    (hl : 0 < l) (hs : 2*J ≤ l) (hp : 0 < F.volume d T J m n)
    (s : Alphabet K l)
    (hv : Design.Valid (F.Npos (F.radius d T w)) (F.bounds (F.radius d T w))
      (F.find (F.radius d T w) hl s)) :
    let qual := F.qualified e hw hw₁ hw₂ h hl hs
    ExactAt (F.productLeft hp hl qual) s ∧ ExactAt (F.productRight hp hl qual) s := by
  have hx := valid_prepared F e hw hw₁ hw₂ h hv
  exact ⟨fun X Y => calcLeft_eq _ hp hx X Y,fun X Y => calcRight_eq _ hp hx X Y⟩

theorem panel_flush {U : Panel.Press K l n d w τ} {s : Alphabet K l}
    (hu : ExactAt U.first s) (hv : ExactAt U.second s) : Wide.Exact U s := by
  intro B m
  rw [Panel.flush,hu,hv]; rfl

end WLMI.ProductBits
