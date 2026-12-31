import Rank2.Forest.Aligned

/-!
# Moving all strips to another point of a fixed support
The code restricts the point to the strips and then calls the
rectangular update. Alignment gives the exact mathematical state
independently of the path used to reach this point.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Circuit
open Internal Bundle Palette Transfer Pencil Run Code Component

variable {A D : Wire} {m s w h H v M N W G F b : ℕ} {J T K : Type} [Field K] [DecidableEq K]
    {P Q : Palette m J T K} {σ : Fin s ↪ Fin m} {g : Gauge K} {a : A K}
    {x y : Fin m → K} {q : Desk A m J T s} {f : Code A (Point m)}
    {p : Tool m s J} {B U : Support m}

def subIndex (he : Inside U B) : Fin (count U) → Fin (count B) :=
  fun i => locate (points_cover B) (points U i) (he _ (mem (points_cover U) i))

theorem subIndex_eq (he : Inside U B) : points B ∘ subIndex he = points U :=
  funext fun _ => locate_eq _ _ _

def Desk.narrow (q : Desk A m J T (count B)) (he : Inside U B) := q.restrict (subIndex he)

theorem Open.narrow {q : Desk A m J T (count B)}
    (hq : Open g q a P x (points B) w h H) (he : Inside U B) :
    Open g (q.narrow he) a P x (points U) w h H := by
  rw [←subIndex_eq he]
  exact hq.restrict _

def Desk.slide [Fintype J] (q : Desk A m J T s) (σ : Fin s ↪ Fin m) (f : Code A (Point m))
    (p : Tool m s J) : Code A (Landing m s J) :=
  .keep (.tab fun i => .atIdx f (σ i)) ((q.pull .fst).jump σ .snd p)

def slideW (s M N W : ℕ) := 4*s + 400*(M*N)+20*W

variable [Fintype J]

theorem Open.slide (hq : Open g q a P x σ w h H)
    (hf : Cost g f a y 0 h) (hp : Works p M N W F G)
    (ha : Aligned P x Q y) (he : ∀ i, i ∉ Set.range σ → x i = y i)
    (hb : Measured Q y g b) :
    ∃ z, Meets ((q.slide σ f p).run (height g) a) z (slideW s M N W) (jumpH M N F G h) ∧
      Open g q.landed (a,z) Q y σ (w+entryW N) b (H+entryH M N F G h) := by
  obtain ⟨S,hS,hQ⟩ := ha.restrict he
  have ht : Cost g (.tab fun i => .atIdx f (σ i)) a (y ∘ σ) (4*s) h := by
    have hs := Cost.table (p := fun i => Code.atIdx f (σ i)) (v := y ∘ σ) (fun i => hf.get (σ i))
    simpa only [Fintype.card_fin,Nat.mul_comm] using hs
  have hy : Cost g (.snd : Code (Both A (Point s)) _) (a,y ∘ σ) (y ∘ σ) 0 h :=
    Cost.snd a ht.low
  have hr := (hq.before (B := Point s) (y ∘ σ)).jump hy hp hS
  refine ⟨_,(keep_meets ht.run hr.run).weaken (by unfold slideW; omega)
    (by unfold jumpH; omega),?_⟩
  have hs := hq.landed (b := b) ht.low hp hS
  rw [hQ,patch_again he] at hs
  exact hs hb

end Rank2.Forest.Circuit
