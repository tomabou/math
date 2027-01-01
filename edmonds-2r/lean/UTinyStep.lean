import UTinyRound

/-!
# A change of centre

Keep a cumulative centre relative to the original input. At every
iteration the network for that centre is freshly computed from the
original arrays. Only a vector addition enters the next centre, so
the stored coordinates grow in height by at most a grid-dependent
increment per iteration.
-/
open Fintype RankTwo.Interaction
set_option autoImplicit false
namespace SymbolicRank.Uniform
open ShortProbe Tiny
variable {I F : Type} [DecidableEq I] [Ix I] {q : ℕ}

def Job.tinyStep (r : Network I) (G : Fin 42 → Slot) (T : Fin q → Slot) (z : I → Slot) :
    Job (Action I) := do
  let _ ← visit
  match ← move r z with
  | none => return .absent
  | some (a,_) =>
    match ← tinyRound a G T with
    | .absent => return .absent
    | .hit v => return .hit (← vadd z v)
    | .shift v => return .shift (← vadd z v)

variable [Fintype I] [Field F] [Height F]

def ShortProbe.StepOK (p : Net I F) (A : List I) (N L k rem : ℕ) (u : Tape F) :
    Action I → Prop
  | .absent => ¬ p.N (support A)
  | .hit v => ∃ x, u.Vec v x (tinyOut N L) ∧ p.ScalarTest x
  | .shift v => ∃ x, u.Vec v x (accumulated (k+1) L) ∧
      0 < rem ∧ p.Centre A x (rem-1)

namespace Checks
variable [DecidableEq F] [Infinite F] {N B L k rem : ℕ}
    {s : Tape F} {r : Network I} {p : Net I F} {A : List I}
    {G : Fin 42 → Slot} {g : Fin 42 → F} {T : Fin q → Slot} {l : Fin q → F}
    {z : I → Slot} {x : I → F}

private theorem centre_height (N B L : ℕ) :
    moveHeight N (starting N B L) ≤ hTiny N B L := by
  unfold hTiny localHeight translated
  omega

private theorem next_height (count : k+rem = N^2) (L : ℕ) :
    accumulated k L + tinyWidth L + 1 ≤ tinyOut N L := by
  rw [accumulated_step]
  exact accumulated_le (by omega) L

theorem tinyStep (hn : card I ≤ N) (qbound : q ≤ 256*(N+1)^3)
    (large : Net.gridLimit I < q) (hp : s.Net r p B) (hg : s.Vec G g L)
    (hl : s.Vec T l L) (ig : Function.Injective g) (il : Function.Injective l)
    (nd : A.Nodup) (all : ∀ i, i ∈ A) (count : k+rem = N^2)
    (hz : s.Vec z x (accumulated k L)) (cz : p.Centre A x rem) :
    Checks s (Job.tinyStep r G T z) (stepFee N) (hTiny N B L) (StepOK p A N L k rem) := by
  have hp' := hp.mono (show B ≤ starting N B L from Nat.le_add_right _ _)
  have hz' := hz.mono ((accumulated_le (N := N) (by omega) L).trans
    (show tinyOut N L ≤ starting N B L from Nat.le_add_left _ _))
  have hround : localHeight (translated N B L) ≤ hTiny N B L := Nat.le_add_right _ _
  have hsum := next_height count L
  have hsum' : accumulated k L + tinyWidth L + 1 ≤ hTiny N B L :=
    hsum.trans (Nat.le_add_left _ _)
  unfold Job.tinyStep
  refine (visit s (hTiny N B L)).bind'
    (d := moveFee N + (roundFee N + (card I*18+2))) (ShortProbe.step_bound hn) le_rfl ?_
  intro t st _ _
  refine (move N hn (hp'.use st) (hz'.use st)).bind'
    (d := roundFee N + (card I*18+2)) le_rfl (centre_height N B L) ?_
  rintro u tu (_|⟨a,h⟩) result
  · exact (result cz.ok).elim
  obtain ⟨_,net,_⟩ := result
  have hnet := net.mono (show moveHeight N (starting N B L) ≤ translated N B L from
    Nat.le_add_right _ _)
  have su := st.trans tu
  refine (tinyRound hn qbound large hnet (hg.use su) (hl.use su) (Nat.le_add_left _ _)
    ig il nd all cz.active).bind' (d := card I*18+2) le_rfl hround ?_
  rintro v uv (_|a|a) ans
  · exact .done (cz.negative ans)
  · obtain ⟨w,hw,hit⟩ := ans
    have on : On (support A) w := fun i hi => (hi (all i)).elim
    refine (vadd (hz.use (su.trans uv)) hw).bind' (d := 0) (Nat.add_zero _).le hsum' ?_
    exact fun _ _ _ sum => .done ⟨_,sum.mono hsum,(cz.positive ⟨on,hit⟩).2⟩
  · obtain ⟨w,hw,next⟩ := ans
    refine (vadd (hz.use (su.trans uv)) hw).bind' (d := 0) (Nat.add_zero _).le hsum' ?_
    exact fun _ _ _ sum => .done ⟨_,sum.mono (accumulated_step k L).le,cz.next next⟩

end Checks
end SymbolicRank.Uniform
