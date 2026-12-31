import Rank2.Forest.Tool

/-!
# A regular translation of a strip
The middle inverse has size twice the support size. Matrix tables
are read only through the precomputed strips.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Circuit
open Internal Bundle Palette Transfer Pencil Run Code

variable {A : Wire} {m s w h H v M N W G D : ℕ} {J T K : Type} [Field K] [DecidableEq K]
    {P : Palette m J T K} {σ : Fin s → Fin m} {g : Gauge K} {a : A K}
    {x : Fin m → K} {q : Desk A m J T s} {y : Fin s → K} {f : Code A (Point s)}
    {p : Tool m s J} {S : Mid s K}

def Desk.shift (q : Desk A m J T s) (σ : Fin s → Fin m) (f : Code A (Point s)) :
    Code A (Mat (Line s) (Line s)) :=
  .matrix fun i j => if i = j then
    .sub (.atIdx f i.1) (.atIdx q.center (σ i.1)) else .lit false

theorem Open.shift (hq : Open g q a P x σ w h H) (hf : Cost g f a y 0 h) :
    Cost g (q.shift σ f) a (scales (y - x ∘ σ))
      (matCost (Fintype.card (Line s)) (Fintype.card (Line s)) 5) (h+h+3) := by
  apply Cost.matrix
  intro i j
  rw [scales,Matrix.diagonal_apply]
  split
  · exact (hf.get i.1).sub (hq.center.get (σ i.1))
  · exact (Cost.lit g a false).weaken (by decide) (by omega)

def Desk.solve (q : Desk A m J T s) (σ : Fin s → Fin m) (f : Code A (Point s))
    (p : Tool m s J) : Code A (Mat (Line s) (Line s)) :=
  let Δ := q.shift σ f
  let U := Code.call .minusM (Merge.ident (Line s) _)
    (Code.call p.sq (.matrix (q.core σ)) Δ)
  Code.call p.sq Δ ((U.seq p.inv).seq .snd)

variable [Fintype J]

theorem Open.core_cost (hq : Open g q a P x σ w h H) (hp : Works p M N W D G) :
    Cost g (.matrix (q.core σ)) a (subB σ P.C) (13*(M*N)) h :=
  ⟨hq.core.pack.weaken (Merge.area_bound hp.pos (Or.inl ⟨hp.width,hp.width.trans hp.le⟩)
    hp.le (by decide)) le_rfl,hq.core.small⟩

theorem Open.west_cost (hq : Open g q a P x σ w h H) (hp : Works p M N W D G) :
    Cost g (.matrix q.west) a (P.leftStrip σ) (13*(M*N)) h :=
  ⟨hq.west.pack.weaken (Merge.area_bound hp.pos (Or.inr ⟨hp.west,hp.width⟩)
    hp.le (by decide)) le_rfl,hq.west.small⟩

theorem Open.east_cost (hq : Open g q a P x σ w h H) (hp : Works p M N W D G) :
    Cost g (.matrix q.east) a (P.rightStrip σ) (13*(M*N)) h :=
  ⟨hq.east.pack.weaken (Merge.area_bound hp.pos (Or.inl ⟨hp.width,hp.east⟩)
    hp.le (by decide)) le_rfl,hq.east.small⟩

theorem Open.solve (hq : Open g q a P x σ w h H) (hf : Cost g f a y 0 h)
    (hp : Works p M N W D G) (hs : Resolves (subB σ P.C) (scales (y - x ∘ σ)) S) :
    Cost g (q.solve σ f p) a S (65*(M*N)+3*W) (Merge.displaceH M N D G h) := by
  have ht := hp.width.trans hp.le
  have hΔ := hq.shift hf
  have h₀ := (Merge.identity (I := Line s) g a).matSub
    ((hq.core_cost hp).matMul hΔ hp.sq ht ht ht)
  have hu := hΔ.matMul (Merge.inverse h₀ hp.inv hp.width hs.regular) hp.sq ht ht ht
  rw [← hs.res_eq]
  refine hu.weaken ?_ le_rfl
  have ha := Merge.area_bound hp.pos (Or.inl ⟨hp.width,ht⟩) hp.le (by decide : 1 ≤ 9)
  have hb := Merge.area_bound hp.pos (Or.inl ⟨hp.width,ht⟩) hp.le (by decide : 5 ≤ 9)
  have hc := Merge.area_bound hp.pos (Or.inl ⟨hp.width,ht⟩) hp.le (by decide : 9 ≤ 9)
  unfold Cost.plusW
  omega

abbrev Landing (m s : ℕ) (J : Type) := Both (Point m)
  (Both (Mat (Line m) (Line s))
    (Both (Mat (Line m) (Line s)) (Mat (Line s) (East m J))))

def landing (P : Palette m J T K) (x : Fin m → K) (σ : Fin s → Fin m)
    (y : Fin s → K) (S : Mid s K) : Landing m s J K :=
  let Z := P.moved (Palette.insert σ S)
  (patch x σ y,P.factor σ S,Z.leftStrip σ,Z.rightStrip σ)

def Desk.jump (q : Desk A m J T s) (σ : Fin s ↪ Fin m) (f : Code A (Point s))
    (p : Tool m s J) : Code A (Landing m s J) :=
  let U := q.solve σ f p
  let L := Code.matrix q.west
  let R := Code.matrix q.east
  let C := Code.matrix (q.core σ)
  let F := Code.call p.tall L U
  .pair (q.masked σ f)
    (.pair F (.pair (.call Cost.plusM L (.call p.tall F C))
      (.call Cost.plusM R (.call p.wide (.call p.sq C U) R))))

theorem Open.jump {σ : Fin s ↪ Fin m}
    (hq : Open g q a P x σ w h H) (hf : Cost g f a y 0 h)
    (hp : Works p M N W D G) (hs : Resolves (subB σ P.C) (scales (y - x ∘ σ)) S) :
    Cost g (q.jump σ f p) a (landing P x σ y S) (400*(M*N)+20*W) (jumpH M N D G h) := by
  have ht := hp.width.trans hp.le
  have hu := hq.solve hf hp hs
  have hL := hq.west_cost hp
  have hR := hq.east_cost hp
  have hC := hq.core_cost hp
  have hF := hL.matMul hu hp.tall hp.west ht ht
  have h₁ := hL.matAdd (hF.matMul hC hp.tall hp.west ht ht)
  have h₂ := hR.matAdd ((hC.matMul hu hp.sq ht ht ht).matMul hR hp.wide ht ht hp.east)
  dsimp only [landing]
  rw [leftStrip_moved,rightStrip_moved]
  refine ((hq.masked σ hf).pair (hF.pair (h₁.pair h₂))).weaken ?_ ?_
  · have ha := Merge.area_bound hp.pos (Or.inr ⟨hp.west,hp.width⟩) hp.le (by decide : 9 ≤ 9)
    have hb := Merge.area_bound hp.pos (Or.inl ⟨hp.width,hp.east⟩) hp.le (by decide : 9 ≤ 9)
    have hm := hp.west.trans (Nat.le_mul_of_pos_right M hp.pos)
    simp only [Line,Fintype.card_prod,Fintype.card_fin] at hm
    unfold Cost.plusW
    omega
  · unfold jumpH movedH factorH
    omega

end Rank2.Forest.Circuit
