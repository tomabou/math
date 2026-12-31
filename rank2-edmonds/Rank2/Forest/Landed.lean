import Rank2.Forest.Jump
import Rank2.OnlineLocal.Sum

/-!
# Sparse entries after a move
Intermediate heights of lazy reads grow additively. The strips themselves
may be bounded afresh from the original center. This keeps nested
translations within a fixed polynomial in the original dimensions.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Circuit
open Internal Bundle Palette Transfer Pencil Run Code

variable {A : Wire} {m s w h H v M N W G D b : ℕ} {J T K : Type} [Field K] [DecidableEq K]
    {P : Palette m J T K} {σ : Fin s ↪ Fin m} {g : Gauge K} {a : A K}
    {x : Fin m → K} {q : Desk A m J T s} {y : Fin s → K} {f : Code A (Point s)}
    {p : Tool m s J} {S : Mid s K}

/-- Compute each correction in a specified index order, including the
order of partial sums for the bound on rational intermediates. -/
def Desk.correction (f : Bank A (Line m) (Line s)) (r : Bank A (Line s) (East m J)) :
    Bank A (Line m) (East m J) :=
  fun i k => Code.fixedSum fun j => .mul (f i j) (r j k)

def Desk.refresh (q : Desk A m J T s) :
    Key m J T → Code (Both A (Landing m s J)) Scalar :=
  let F : Bank (Both A (Landing m s J)) (Line m) (Line s) :=
    Code.get (.seq .snd (.seq .snd .fst))
  let U := Desk.correction F (Bank.pull .fst q.east)
  fun k =>
    let Z := Code.seq .fst (q.base k)
    match k with
    | .core i j => .add Z (U i (.inl j))
    | .terminal i j => .add Z (U i (.inr j))
    | .frozen _ => Z

def Desk.landed [Fintype J] (q : Desk A m J T s) : Desk (Both A (Landing m s J)) m J T s where
  center := .seq .snd .fst
  base := q.refresh
  west := Code.get (.seq .snd (.seq .snd (.seq .snd .fst)))
  east := Code.get (.seq .snd (.seq .snd (.seq .snd .snd)))

def entryW (N : ℕ) := N*10+2

structure Measured (P : Palette m J T K) (x : Fin m → K) (g : Gauge K) (h : ℕ) : Prop where
  center : Stage.Bounded g h x
  core : Small g h P.C
  right : Small g h P.R

omit [DecidableEq K] in
theorem Measured.west (hb : Measured P x g h) (σ : Fin s → Fin m) :
    Small g h (P.leftStrip σ) := fun i j => hb.core i (atLine σ j)

omit [DecidableEq K] in
theorem Measured.east (hb : Measured P x g h) (σ : Fin s → Fin m) :
    Small g h (P.rightStrip σ) := by
  rintro i (j|j)
  · exact hb.core (atLine σ i) j
  · exact hb.right (atLine σ i) j

variable [Fintype J]

theorem Open.landed (hq : Open g q a P x σ w h H) (hf : Low g h (Point s) y)
    (hp : Works p M N W D G) (hs : Resolves (subB σ P.C) (scales (y - x ∘ σ)) S)
    (hb : Measured (P.moved (Palette.insert σ S)) (patch x σ y) g b) :
    Open g q.landed (a,landing P x σ y S) (P.moved (Palette.insert σ S))
      (patch x σ y) σ (w+entryW N) b (H+entryH M N D G h) := by
  let Z := landing P x σ y S
  have hu := hq.before (B := Point s) y
  have he := hu.solve (Cost.snd a hf) hp hs
  have hF := (hu.west_cost hp).matMul he hp.tall hp.west (hp.width.trans hp.le)
    (hp.width.trans hp.le)
  have h₀ : Delivers g (Code.get (.seq .snd (.seq .snd .fst))) (a,Z) (P.factor σ S)
      4 (factorH M N D G h) := Delivers.read (w := 0)
    (show Reads g (.seq .snd (.seq .snd .fst) : Code (Both A (Landing m s J)) _)
      (a,Z) _ 0 _ from ⟨rfl,le_rfl,Nat.zero_le _⟩) hF.low
  have hU : Delivers g (Desk.correction (Code.get (.seq .snd (.seq .snd .fst)))
      (Bank.pull .fst q.east)) (a,Z) (P.factor σ S * P.rightStrip σ)
      (Fintype.card (Line s)*(4+(4+1)+1)+1)
      (Fintype.card (Line s)*(factorH M N D G h+h+2+3)+2) := by
    intro i k
    rw [Matrix.mul_apply]
    exact Gives.fixedSum fun j => (h₀ i j).mul (hq.east.before Z j k)
  have hZ := hq.before (B := Landing m s J) Z
  refine ⟨⟨⟨rfl,le_rfl,Nat.zero_le _⟩,hb.center⟩,?_,
    Delivers.read (w := 0) ⟨rfl,le_rfl,Nat.zero_le _⟩ (hb.west σ),
    Delivers.read (w := 0) ⟨rfl,le_rfl,Nat.zero_le _⟩ (hb.east σ)⟩
  have hw : w + (Fintype.card (Line s)*(4+(4+1)+1)+1+1) ≤ w+entryW N := by
    have := hp.width
    unfold entryW
    omega
  have hh : H+(Fintype.card (Line s)*(factorH M N D G h+h+2+3)+2)+3 ≤
      H+entryH M N D G h := by
    have he := Nat.mul_le_mul_right (factorH M N D G h+h+5) hp.width
    unfold entryH
    rw [show factorH M N D G h+h+2+3=factorH M N D G h+h+5 by omega]
    omega
  rintro (⟨i,j⟩|⟨i,j⟩|t)
  · rw [read_moved_core]
    exact ((hZ.base (.core i j)).add (hU i (.inl j))).weaken hw hh
  · rw [read_moved_terminal]
    exact ((hZ.base (.terminal i j)).add (hU i (.inr j))).weaken hw hh
  · exact (hZ.base (.frozen t)).weaken (Nat.le_add_right ..) (Nat.le_add_right ..)

end Rank2.Forest.Circuit
