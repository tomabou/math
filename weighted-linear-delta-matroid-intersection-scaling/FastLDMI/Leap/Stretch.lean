import FastLDMI.Leap.Delay

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Leap
open Arbor Polar Motion Isle Stability Rise
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {d : Decision V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}

def sweep (x : Store V K) (h : V) (f : V → K) : Decision V K :=
  ⟨x.m,fun _ => .off,fun i => f i / f (x.m h)⟩

def upward (C : Finset V) (x : Store V K) (h : V) (u : ℤ) (i : V) :=
  if i ∈ C then (if i = x.m h then x.q i + u else x.q i - u) else x.q i

def lengthen (x : Store V K) (d : Decision V K) (h : V) (u : ℤ) (i : V) :=
  if i = x.m h then Grove.prolong x.B (Grove.row x d) u (x.nodes i) else x.nodes i

def raised (C : Finset V) (x : Store V K) (h : V) (f : V → K) (u : ℤ) : Store V K :=
  ⟨⟨x.m,upward C x h u,x.B⟩,lengthen x (sweep x h f) h u⟩

def soar (C : Finset V) (x : Store V K) (h : V) (f : V → K) (u : ℤ) :=
  Prune.trim univ (raised C x h f u)

structure High (C : Finset V) (x : Store V K) (p : ℤ) (f : V → K) (h : V) : Prop where
  fit : Ready C x p f h
  member : h ∈ C
  old : ∃ l g b a, x.nodes (x.m h) = .fork l g b a

namespace High
variable (z : Scene P C x L) (t : Beam C x.q p f) (v : High C x p f h)

include z v
theorem hub : x.m h ∈ C := z.internal v.member

theorem iff (i : V) : x.m i = x.m h ↔ i ∈ C :=
  ⟨fun w => (z.link w).mpr v.member,fun w => v.fit.1 i w h v.member⟩

theorem move (u : ℤ) :
    Arbor.Shift (fun i => x.m i = x.m h) (x.m h) x.q (upward C x h u) u :=
  fun i q => if_pos ((iff z v i).mp q)

omit v in
theorem coherent (h : V) (f : V → K) : (sweep x h f).Coherent :=
  fun _ => z.forest.fixed _ trivial

omit z in
theorem one : (sweep x h f).row (x.m h) = 1 := div_self v.fit.2.2

include t
omit z in
theorem bound (i : V) (n : (sweep x h f).row i ≠ 0) : x.q (x.m h) ≤ x.q i := by
  rw [v.fit.2.1]
  exact t.source _ (by intro k; exact n (by simp [sweep,k]))

theorem order : Respects x.q x.q (sweep x h f).back := by
  intro i j n
  by_cases a : i = j
  · rw [a]
  have b : (sweep x h f).mix i j ≠ 0 := by
    rw [Decision.back,sub_apply,one_apply_ne a,zero_sub,neg_ne_zero] at n
    exact n
  rw [Decision.mix,of_apply] at b
  split at b
  · rename_i c
    rw [Decision.rate] at b
    split at b
    · contradiction
    have u := bound t v j b
    have r : j ∈ C := by
      by_contra o
      exact b (by simp [sweep,t.localize j o])
    rw [← show x.m j = i from c,(iff z v j).mpr r]; exact u
  contradiction
end High


end
end FastLDMI.Leap
