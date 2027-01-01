import FastLDMI.Tier.Focus.Seek
import FastLDMI.Tier.Stream.Charge

/-! # After the large branches, no large candidate can appear -/

open Matrix Finset LDMI
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Focus
open Polar Arbor Unroll Inventory Pulse Traverse
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {P P₀ : Book V K} {M N A : Polar.Change V K} {Y Z : Bin V K}
  {i j h : V} {l : ℤ} {f : V → K} {B : Bed V K} {c : V → Twig V K}
  {a b p q : ℕ}
  {x y : State V K} {t : Policy} {z : Traverse.View V K}
  {r : Axis V} {D : Disk V K} {v : Batch.Frame V K} {s : Traverse.Entry V K}
  {u : Store V K} {es : List (Traverse.Entry V K)}


theorem barred.step (d : barred t x) (w : Traverse.Opened t x a b h l z)
    (u : ¬Wide t x h) : barred t (descend x h l z) := by
  intro i l' f B c p g
  have q := p.fixed
  by_cases a : x.m i = h
  · have b := Stream.strict w i a
    dsimp only at b
    rw [q] at b
    exact u (le_trans g b.le)
  have fixed : x.m i = i := (old_m a).symm.trans q
  have eq := w.outside a
  dsimp only at eq
  rw [q,fixed] at eq
  rw [Wide,eq] at g
  apply d i l' f B c _ g
  have m : (descend x h l z).nodes i = x.nodes i := if_neg a
  have c' : (descend x h l z).depth i = x.depth i := if_neg a
  exact ⟨fixed,m.symm.trans p.tag,fun _ => by rw [← c']; exact p.allowed (by rwa [eq])⟩

def big (t : Policy) (s : Traverse.Entry V K) := t.threshold ≤ s.item.scope.card

theorem big_write (t : Policy) (x : State V K) (h : V) (l : ℤ) (z : Traverse.View V K) :
    big t (write x h l z) ↔ Wide t x h := by
  classical
  unfold big Wide size
  have e : (write x h l z).item.scope = univ.filter (x.part h) := by
    ext i
    simp [write,Unroll.emit,Unroll.mem_covers,State.part]
  rw [e]

def Sorted (t : Policy) (es : List (Traverse.Entry V K)) :=
  es.Pairwise (fun i j => big t i → big t j)

omit [Fintype V] [DecidableEq V] [Field K] in
theorem Sorted.snoc (g : Sorted t es) (q : big t s ∨ ∀ i ∈ es, ¬big t i) :
    Sorted t (es ++ [s]) := by
  rw [Sorted,List.pairwise_append]
  refine ⟨g,by simp,?_⟩
  intro i h j p y
  obtain rfl := List.mem_singleton.mp p
  exact q.resolve_right (fun z => z i h y)


end
end FastLDMI.Tier.Focus
