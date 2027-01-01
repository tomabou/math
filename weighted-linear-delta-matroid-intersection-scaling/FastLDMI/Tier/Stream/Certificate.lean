import FastLDMI.Tier.Traverse.Run
import FastLDMI.OrderTape.Number

/-! # The local data and nesting discipline of the tape -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Stream
open Polar Arbor Traverse Pulse
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {P P₀ : Book V K} {M N A : Polar.Change V K} {Y Z : Bin V K}
  {i j h : V} {l : ℤ} {f : V → K} {B : Bed V K} {c : V → Twig V K}
  {a b p q : ℕ} {x y : State V K} {t : Policy} {z : Traverse.View V K}
  {r : Axis V} {D : Disk V K} {v : Batch.Frame V K} {s : Entry V K}
  {es : List (Entry V K)}

structure Good (s : Entry V K) : Prop where
  origin : s.origin ∈ s.item.scope
  hub : s.item.hub ∈ s.item.scope
  row : s.item.row s.origin = 1
  localRow : ∀ i, i ∉ s.item.scope → s.item.row i = 0
  inside : ∀ i ∈ s.item.scope, s.item.low.m i ∈ s.item.scope
  fixed : ∀ i ∈ s.item.scope, s.item.low.m (s.item.low.m i) = s.item.low.m i
  diag : ∀ i ∈ s.item.scope, s.item.low.B i i = 0
  skew : ∀ i ∈ s.item.scope, ∀ j ∈ s.item.scope, s.item.low.B i j = -s.item.low.B j i
  border : ∀ i ∈ s.item.scope, ∀ j ∈ s.item.scope, s.item.low.B i j ≠ 0 →
    s.item.low.m i ≠ s.item.low.m j
  group : ∀ i, s.deck.group i = s.item.hub ↔ i ∈ s.item.scope
  receipt : ∀ v, s.frame = some v → ∃ P P₀ M A N,
    File P P₀ v.under (s.deck.part s.item.hub) s.item.hub s.deck.q M s.item.len
      (v.collect s.item.hub) A N

theorem good (w : Opened t x a b h l z) : Good (write x h l z) := by
  obtain ⟨P,A,N,u,k,b₀,c⟩ := w.old
  have s (i : V) : i ∈ (write x h l z).item.scope ↔ x.part h i :=
    Unroll.mem_covers x.toStripe h i
  have n : x.m z.origin = h := b₀.center
  refine ⟨(s _).mpr n,(s _).mpr w.fixed,?_,?_,fun i p =>
    (s _).mpr (c.toSheet.internal ((s _).mp p)),fun _ p => c.fixed _ ((s _).mp p),
    fun _ p => c.diag _ ((s _).mp p),fun _ p _ q => c.skew _ _ ((s _).mp p) ((s _).mp q),
    fun _ p _ q => c.border _ _ ((s _).mp p) ((s _).mp q),fun i => (s i).symm,?_⟩
  · exact (if_pos n).trans b₀.ready.1
  · intro i v
    exact if_neg (mt (s _).mpr v)
  intro v e
  obtain ⟨P,M,u⟩ := w.valid.stored w.fixed
  have b := w.disk.link u
  cases b with
  | ordinary => contradiction
  | packet file =>
    cases Option.some.inj e
    exact ⟨_,_,_,_,_,file⟩

def Uniform (s u : Entry V K) :=
  ∀ i j, i ∈ s.item.scope → j ∈ s.item.scope → (i ∈ u.item.scope ↔ j ∈ u.item.scope)

namespace Path
variable (w : Walk t y p q es x a b)
include w

theorem records : ∀ s ∈ es, Good s := by
  induction w with
  | nil => simp
  | snoc _ v _ _ ih =>
    intro s g
    rcases List.mem_append.mp g with m|m
    · exact ih s m
    rw [List.mem_singleton] at m
    exact m ▸ good v

theorem shared (m : s ∈ es) (e : i ∈ s.item.scope) (g : j ∈ s.item.scope) :
    x.m i = x.m j := by
  induction w with
  | nil => contradiction
  | snoc _ v _ _ ih =>
    rcases List.mem_append.mp m with t|t
    · exact v.finer (ih t)
    rw [List.mem_singleton] at t
    subst s
    exact ((Unroll.mem_covers ..).mp e).trans ((Unroll.mem_covers ..).mp g).symm

theorem nested : es.Pairwise Uniform := by
  induction w with
  | nil => exact .nil
  | snoc w v _ _ ih =>
    rw [List.pairwise_append]
    refine ⟨ih,List.pairwise_singleton ..,?_⟩
    intro s m u q i j e g
    rw [List.mem_singleton] at q
    subst u
    have z := v.finer (shared w m e g)
    simp only [write,Unroll.emit,Unroll.mem_covers,z]

end Path

end
end FastLDMI.Tier.Stream
