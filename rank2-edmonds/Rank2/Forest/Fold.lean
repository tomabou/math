import Rank2.Forest.Batch

/-! Combining two computations rooted at a common desk.
The parent runs both child computations once and retains their two
positions by reference for the numerical merge. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Circuit
open Internal Component Run Code

variable {A : Wire} {m d n w v u : ℕ} {K J T : Type} [Field K] [DecidableEq K] [Fintype J]
    {g : Gauge K} {E : Engine d m J} {L : Capacity} {a : A K} {B : Support m}
    {P : Palette m J T K} {x : Fin m → K} {z : Fin d → K} {Z : Code A (Point d)}
    {q : Desk A m J T (count B)} {l k : List (Test (Key m J T))}
    {f f' : Code A (Point m)}

def Desk.fold (E : Engine d m J) (Z : Code A (Point d)) (B : Support m) (u : ℕ)
    (q : Desk A m J T (count B))
    (l k : List (Test (Key m J T))) (f f' : Code A (Point m)) : Code A (Point m) :=
  .keep (.pair f f')
    (Desk.blend E (.seq .fst Z) B u (q.pull .fst) l k (.seq .snd .fst) (.seq .snd .snd))

theorem Loaded.fold (hq : Loaded g L (n+1) q a P x (points B))
    (hE : Rated E L) (hz : Alphabet g L Z a z)
    (hs : count B ≤ L.size) (hu : count B ≤ u) (hw : u ≤ L.length)
    (hl : weight l ≤ u) (hk : weight k ≤ u)
    (hf : Runs g f a (Offer g L.point P x B l) w L.peak)
    (hf' : Runs g f' a (Offer g L.point P x B k) v L.peak) :
    Runs g (Desk.fold E Z B u q l k f f') a (Blended g L z P x B (l++k))
      ((w+v)+blendW L (count B) u) L.peak := by
  obtain ⟨y,hy,he⟩ := hf
  obtain ⟨t,ht,hf⟩ := hf'
  have h₁ : Low g L.height (Point m) y := fun i => (he.bounded i).trans hE.point_le
  have h₂ : Low g L.height (Point m) t := fun i => (hf.bounded i).trans hE.point_le
  have hp := Cost.snd a (show Low g L.height (Both (Point m) (Point m)) (y,t) from ⟨h₁,h₂⟩)
  have hq' := hq.before (D := Both (Point m) (Point m)) (y,t)
  have hv := hq'.blend hE (hz.before _) hs hu hw hl hk he hf hp.left hp.right
  exact (Runs.after (pair_meets hy ht) hv).weaken le_rfl (by omega)

end Rank2.Forest.Circuit
