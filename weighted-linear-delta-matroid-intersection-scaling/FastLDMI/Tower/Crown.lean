import FastLDMI.Tower.Push

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Tower
open Polar Arbor Unroll Isle
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Input V K} {D C E : Finset V} {A B L N : Matrix V V K} {i j h : V}
  {n k t a z m M p u v : ℕ} {s : Fin k → Event V K} {o : Event V K}
  {w : Path P D s} {x y : Store V K} {f : V → K} {b : Bed V K}
  {r : V → Twig V K} {l : ℤ} {τ : Twig V K} {q : V → ℤ}
open Crossing Stash
variable {X Y Z : List (Stash.Trace V)} {e : Stash.Trace V}
open Ridge
variable {j₀ : Fin k} {c : Fin k → ℕ} {m₀ m₁ : ℕ}
open Small
open Motion Stability
variable {d : Motion.Decision V K} {α : ℤ} {μ : V → V}
variable  {G : Finset V}
variable {I : Finset V}
variable {J : Finset V} {F : V → List (Stash.Trace V)} {ρ : List (Event V K)}


/-- Only the entries at G are read from the stored row. -/
def stamp (G : Finset V) (h : V) (l : ℤ) (f : V → K) (b : Bed V K) : Event V K :=
  ⟨G,h,fun i => if i ∈ G then f i else 0,l,b⟩

def peak (G : Finset V) (h : V) (x : Store V K) := match x.nodes h with
  | .fork l f b _ => stamp G h l f b
  | _ => stamp G h 0 (fun _ => 0) x.toBed

theorem peak_at (v : x.nodes h = .fork l f b r) (G : Finset V) :
    peak G h x = stamp G h l f b := by rw [peak,v]

structure Crown (C : Finset V) (x : Store V K) (o : Event V K) : Prop where
  hub : o.hub ∈ o.scope
  group : o.scope = part C x.m o.hub
  fork : ∃ l f b r, x.nodes o.hub = .fork l f b r ∧ o = stamp o.scope o.hub l f b

namespace Crown
variable (w₀ : Crown C x o)
include w₀

theorem sub : o.scope ⊆ C := w₀.group ▸ smaller ..

theorem root (w : i ∈ o.scope) : x.m i = o.hub := (mem_part.mp (w₀.group ▸ w)).2

theorem check : o = peak o.scope o.hub x := by
  obtain ⟨l,f,b,r,v,e⟩ := w₀.fork
  rw [peak_at v]; exact e

theorem same (g : o.scope = G) (e : o.hub = h) : o = peak G h x := by
  rw [← e,← g]; exact w₀.check

theorem form (v : i ∈ o.scope) :
    stack C x i = snap o :: (stack C x i).tail := by
  obtain ⟨l,f,b,r,w,e⟩ := w₀.fork
  have k : snap o = ⟨o.scope,l,b.q o.hub⟩ := congrArg snap e
  rw [Stash.stack,w₀.root v,w,visit,← w₀.group,k,List.tail_cons]

theorem real (z : Forest P (inside C) x L) :
    Real P (inside o.scope) o.hub x.q L (x.nodes o.hub) := by
  have e := z.stored _ (w₀.sub w₀.hub)
  rw [w₀.root w₀.hub,← part_def,← w₀.group] at e
  exact e

theorem short (g : Tier.Normal n .empty (inside C) x)
    (u : Fintype.card V < n) (e : x.nodes o.hub = .fork l f b r) :
    Tier.ShortRow (inside o.scope) o.hub l f b.q := by
  have d := g _ (w₀.sub w₀.hub)
  rw [w₀.root w₀.hub,e,← part_def,← w₀.group] at d
  cases d with
  | held _ y _ => cases y
  | fork _ j _ => exact j ((card_le_univ _).trans_lt u)
end Crown


end
end FastLDMI.Tower
