import FastLDMI.TS2.Loom.Request
import FastLDMI.Global.Slate.Map
import FastLDMI.TS2.Chip.Rim
import FastLDMI.TS2.Strip.Packed

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2.Loom
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
open Physical Small Isle Compress
open Pulse (ref read put tab collect vector bind_val bind_time ref_val ref_time tab_val tab_le
  vector_val vector_time restrict restrict_time restrict_val)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    {P : Input V K} {L : Matrix V V K} {x : Bed V K}
    {C : Finset V} {h j : V} {a n m : ℕ} {d : Fin a → V} {γ : V → Fin a}
    {e : Fin n → V} {idx : V → Fin n} {b k : Fin n}
    {mark : Fin n → Fin a} {hub : Fin n → Fin n} {l : List (Fin n)}
    {v : Ambient.Layout V} {g : List V}

def labels (f : Fin n → Fin n) : Slots (Fin n) where
  hub := f
  height := 0
  usable := univ

/-- All indices in the component use a local numbering. Only mark
returns to addresses on the ambient matrix. -/
structure Selected (d : Fin a → V) (e : Fin n → V) (x : Bed V K) (C : Finset V) (h : V)
    (mark : Fin n → Fin a) (hub : Fin n → Fin n) (b k : Fin n) : Prop where
  span : Span (inside C) e
  root : e k = h
  table : ∀ i, d (mark i) = e i
  split : ∀ i, e (hub i) = x.m (e i)
  fixed : hub b = b
  top : Spoke.Top C x.m (e b)

theorem select (f : Span (inside C) e) (y : Surface P (inside C) x L)
    (z : h ∈ C) (g : Spoke.Top C x.m j)
    (t : Function.LeftInverse idx e) (p : ∀ i ∈ C, d (γ i) = i) :
    Selected d e x C h (γ ∘ e) (idx ∘ (x.m ∘ e)) (idx j) (idx h) := by
  have i (v : V) (b : v ∈ C) : e (idx v) = v := by
    obtain ⟨k,rfl⟩ := f.fill _ b
    rw [t k]
  obtain ⟨k,u⟩ := mem_sons.mp g.1
  refine ⟨f,i h z,fun i => p _ (f.mem i),fun k => i _ (y.internal (f.mem k)),?_,?_⟩
  · simp only [Function.comp_apply,i j k,u]
  rwa [i j k]

theorem Selected.part (s : Selected d e x C h mark hub b k) :
    (univ.filter (fun i => hub i = b)).image e = Small.part C x.m (e b) := by
  ext i
  constructor
  · intro r
    obtain ⟨j,p,rfl⟩ := mem_image.mp r
    exact mem_part.mpr ⟨s.span.mem j,(s.split j).symm.trans (congrArg e (mem_filter.mp p).2)⟩
  intro r
  obtain ⟨j,rfl⟩ := s.span.fill _ (mem_part.mp r).1
  exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,
    s.span.inj ((s.split _).trans (mem_part.mp r).2)⟩,rfl⟩

end
end FastLDMI.TS2.Loom
