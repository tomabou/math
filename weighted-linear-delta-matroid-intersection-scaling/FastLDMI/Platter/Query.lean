import FastLDMI.Platter.Shape

open Matrix Finset LDMI LDMI.Check Sum
open scoped Matrix symmDiff
namespace FastLDMI.Platter
open Global Global.Finder Polar Bundle Arms Arbor Scaling Small Pulse Redo
noncomputable section
set_option synthInstance.maxSize 1800
variable {T I K : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [Field K] [DecidableEq K] {F : Chart T I K} {X : Store (Axes T I) K}
    {L A : Square T I K} {x : Bed (Axes T I) K} {H D : Finset (Axes T I)}
    {Y Y₀ : Badge.Info (Axes T I) K} {z : Axes T I → Spoke.Cell (Axes T I) K}
    {N M R γ b c t n f g w a₀ m : ℕ} {ε C : ℝ}
    {d : Plan ε (Axes T I) K} {q : Cap} {h : Compressed.Catalog}
    {s : Surface (plant F) All x L}
    {tt : Axis T} {ii : Axis I} {ll : Axis (Axes T I)}

open Blocking.Tree

def routine (tt : Axis T) (ii : Axis I) (ll : Axis (Axes T I)) (h : Compressed.Catalog)
    (n : ℕ) (s : Slots (Axes T I)) (H : Finset (Axes T I)) :
    Scaling.Task (Batch.Plain T I K (Cache (Axes T I))) (Batch.Result T I) :=
  Batch.task tt ii ll (h.task (K:=K) tt ll n s H) (procedure (extract ll))

theorem routine_det (tt : Axis T) (ii : Axis I) (ll : Axis (Axes T I))
    (u : Compressed.Uniform h C ε) (n : ℕ) (s : Slots (Axes T I)) (H : Finset (Axes T I)) :
    (routine (K:=K) tt ii ll h n s H).Deterministic := by
  unfold routine
  apply Batch.det
  · exact u.det tt ll n s H
  exact deterministic (extract ll)

def query (tt : Axis T) (ii : Axis I) (ll : Axis (Axes T I)) (u : Compressed.Uniform h C ε)
    (n : ℕ) (view : View (Axes T I) K) (live : Finset T) (g : ℕ) := do
  let H ← fst view
  let x ← snd view
  let s ← fst x
  let y ← snd x
  let B ← fst y
  let z ← snd y
  let goal ← Pulse.join live g
  let r ← Pulse.join z goal
  let w ← Pulse.join B r
  let arg ← Pulse.join s w
  Pulse.call (routine (K:=K) tt ii ll h n s H)
    (routine_det (K:=K) tt ii ll u n s H) arg (∅,∅,0)

def total (tt : Axis T) (ii : Axis I) (ll : Axis (Axes T I))
    (γ a n m w k : ℕ) :=
  100+Batch.fee tt ii ll+outlay ll γ+budget a n m w (2*k)

structure Fits (T I : Type) [Fintype T] [Fintype I] (n m g w : ℕ) : Prop where
  positive : 0 < g
  goal : g ≤ n
  space : 1 + Fintype.card T + 2 * Fintype.card (Axes T I) ≤ n
  cover : n ≤ m^2
  enough : g ≤ w^2

variable {v : Shelf s.ports K} {j : Finset T} {l : ℕ}

theorem uniform (u : Compressed.Uniform h C ε) (tt : Axis T) (ll : Axis (Axes T I))
    (q : Root v univ) (d : Fits T I n m g w)
    (p : Compressed.Shape v.slots H) (a : Compressed.Range v.slots n g H.card)
    (x : ∀ i j, v.slots.hub i = v.slots.hub j → dense v i j = 0) :
    ∃ t D b,
      Task.Under (h.task tt ll n v.slots H) (wire v,F.live,g) (t,D)
        (budget (fee C ε n) n m w (Shelf.charged v.slots.track v.slots.hub H D).card) ∧
      Query.Selected (wire v) F.live g t D b := by
  have a₁ : Alt (rearrange v.slots (dense v)) := by rw [rearranged]; exact q.alt_wire
  have a₂ : ∀ D, Reg (rearrange v.slots (dense v)) (axes ∅ D) → D = ∅ := by
    rw [rearranged]
    exact fun _ => q.neutral
  have z := u.run tt ll F.live p a x a₁ a₂ d.positive d.goal d.space d.cover d.enough
  rwa [rearranged] at z

theorem assemble (u : Compressed.Uniform h C ε) (tt : Axis T) (ii : Axis I) (ll : Axis (Axes T I))
    (q : Root v univ) (a : v.Affordable H 1)
    (b : Query.Selected (wire v) F.live g j D l)
    (r : Task.Under (h.task tt ll n v.slots H) (wire v,F.live,g) (j,D)
      (budget (fee C ε n) n m w (Shelf.charged v.slots.track v.slots.hub H D).card))
    {z₀ : Cache (Axes T I)}
    (y : (procedure (extract ll)).Under (z₀,v.ranking.toTrack.top D) (resolvedAxes v D) (outlay ll γ)) :
    (query (K:=K) tt ii ll u n (H,v.slots,dense v,z₀) F.live g).Ensures
      (· = (j,resolved v D,l)) (total tt ii ll γ (fee C ε n) n m w (resolved v D).card) := by
  have t := Batch.execute tt ii ll _ _ b r y
  have p := call_under (p:=routine (K:=K) tt ii ll h n v.slots H)
    (routine_det (K:=K) tt ii ll u n v.slots H) (∅,∅,0) t
  unfold query
  apply Ensures.mono
  · apply after_time (le_refl 2)
    apply after_time (le_refl 2)
    apply after_time (le_refl 2)
    apply after_time (le_refl 2)
    apply after_time (le_refl 2)
    apply after_time (le_refl 2)
    apply after_time (le_refl 4)
    apply after_time (le_refl 4)
    apply after_time (le_refl 4)
    apply after_time (le_refl 4)
    exact p
  have k := countable q b a
  have z' : budget (fee C ε n) n m w (Shelf.charged v.slots.track v.slots.hub H D).card ≤
      budget (fee C ε n) n m w (2*(resolved v D).card) := by
    unfold Blocking.Tree.budget
    gcongr
  unfold total
  omega

end
end FastLDMI.Platter
