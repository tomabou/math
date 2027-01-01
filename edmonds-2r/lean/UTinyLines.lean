import UTinyScans

/-!
# Preserving the old interactions on one line

One full vector is tabulated for each candidate on this line. Checking
the target edge, activity, and persistence of every old interaction uses
only restrictions to the three trial blocks and up to two endpoints.
-/
open Fintype RankTwo.Interaction
set_option autoImplicit false
namespace SymbolicRank.Uniform
open ShortProbe
variable {I F : Type} [DecidableEq I] [Ix I] {q : ℕ}

namespace Job

def tinyKeep (r : Network I) (z : I → Slot) (W : List I) (a : I × I) : Job Bool := do
  let f ← tinyPairAt r z W a.1 a.2
  return f.keep

def tinyLineAt (r : Network I) (z : I → Slot) (W : List I) (i j : I) : Job Bool := do
  let f ← tinyPairAt r z W i j
  let keep ← every (tinyKeep r z W)
  return f.edge && keep

def tinyLineProbe (r : Network I) (G : Fin 42 → Slot) (w : Directed I) (t : Slot) :
    Job (Option (I → Slot)) := do
  let v ← vscale t (vector 0 G (triple w.2.2))
  let ok ← tinyLineAt r v (nodes (triple w.2.2)) w.1 w.2.1
  return if ok then some v else none

def tinyLines (r : Network I) (G : Fin 42 → Slot) (T : Fin q → Slot) (w : Directed I) :=
  scan (fun t => tinyLineProbe r G w (T t))

end Job

namespace Checks
variable [Fintype I] [Field F] [Height F] [DecidableEq F]
    {N b L : ℕ} {s : Tape F} {r : Network I} {p : Net I F}
    {G : Fin 42 → Slot} {g : Fin 42 → F} {T : Fin q → Slot} {l : Fin q → F}
    {A : List I} {w : Directed I}

theorem tinyLineAt {z : I → Slot} {x : I → F} (hp : s.Net r p b)
    (hz : s.Vec z x b) (W : List I) (short : W.length ≤ 3)
    (on : On (support W) x) (i j : I) :
    Checks s (Job.tinyLineAt r z W i j)
      (singleFee + (card (I × I)*(singleFee+12) + 2)) (Tiny.localHeight b)
      (fun _ ok => ok = true ↔ p.lineWin i j x) := by
  unfold Job.tinyLineAt
  refine (tinyPairAt hp hz W short on i j).bind'
    (d := card (I × I)*(singleFee+12) + 2) le_rfl le_rfl ?_
  intro t h f flags
  refine (every (P := fun a : I × I => p.keepPair x a.1 a.2) (s := t) (c := singleFee)
    (H := Tiny.localHeight b) (f := Job.tinyKeep r z W) ?_).bind' (d := 0) le_rfl le_rfl ?_
  · intro a u k
    unfold Job.tinyKeep
    refine (tinyPairAt (hp.use (h.trans k)) (hz.use (h.trans k)) W short on a.1 a.2).bind'
      (d := 0) le_rfl le_rfl ?_
    exact fun _ _ _ v => .done v.2.2
  · intro u _ keep hk
    exact .done (by simp only [Bool.and_eq_true,flags.2.1,hk,Net.lineWin])

private theorem width_le (L : ℕ) : L+(L+1)+1 ≤ tinyWidth L := by
  unfold tinyWidth
  omega

private theorem line_height {L b : ℕ} (wide : tinyWidth L ≤ b) :
    L+(L+1)+1 ≤ Tiny.localHeight b := by
  unfold Tiny.localHeight
  exact (width_le L).trans (wide.trans (by omega))

theorem tinyLineProbe (hn : card I ≤ N) (hp : s.Net r p b) (hg : s.Vec G g L)
    (hl : s.Vec T l L) (wide : tinyWidth L ≤ b) (ig : Function.Injective g)
    (nd : A.Nodup) (all : ∀ i, i ∈ A) (miss : ∀ a, ¬ scalar p g a)
    (win : edge p g w) (t : Fin q) :
    Checks s (Job.tinyLineProbe r G w (T t)) (lineTrialFee N) (Tiny.localHeight b)
      (fun u ans => match ans with
      | none => ¬ p.lineWin w.1 w.2.1 (l t • vector 0 g (triple w.2.2))
      | some v => ∃ x, u.Vec v x (tinyWidth L) ∧ p.Advance A x) := by
  unfold Job.tinyLineProbe
  refine (vscale (hl t) (hg.probe (triple w.2.2))).bind'
    (d := singleFee + (card (I × I)*(singleFee+12) + 2))
    (oneLine_bound hn) (line_height wide) ?_
  intro v k z raw
  have hz := raw.mono (width_le L)
  refine (tinyLineAt (hp.use k) (hz.mono wide) _ (triple_length w.2.2)
    ((on g _).smul (l t)) w.1 w.2.1).bind' (d := 0) (Nat.add_zero _).le le_rfl ?_
  rintro _ d (_|_) test
  · exact .done (fun yes => Bool.false_ne_true (test.mpr yes))
  · exact .done ⟨_,hz.use d,win.advance nd all ig miss (test.mp rfl)⟩

theorem tinyLines (hn : card I ≤ N) (qbound : q ≤ 256*(N+1)^3)
    (large : Net.gridLimit I < q) (hp : s.Net r p b) (hg : s.Vec G g L)
    (hl : s.Vec T l L) (wide : tinyWidth L ≤ b) (ig : Function.Injective g)
    (il : Function.Injective l) (nd : A.Nodup) (all : ∀ i, i ∈ A) (act : p.Active)
    (miss : ∀ a, ¬ scalar p g a) (win : edge p g w) :
    Checks s (Job.tinyLines r G T w) (linesFee N) (Tiny.localHeight b)
      (fun u ans => match ans with
      | none => False
      | some v => ∃ x, u.Vec v x (tinyWidth L) ∧ p.Advance A x) := by
  unfold Job.tinyLines
  refine ((scan (s := s) (c := lineTrialFee N) (H := Tiny.localHeight b)
    (P := fun u v => ∃ x, u.Vec v x (tinyWidth L) ∧ p.Advance A x)
    (fail := fun t => ¬ p.lineWin w.1 w.2.1 (l t • vector 0 g (triple w.2.2)))
    (f := fun t => Job.tinyLineProbe r G w (T t)) ?_).mono (lines_bound qbound) le_rfl).map ?_
  · intro t u h
    refine (tinyLineProbe hn (hp.use h) (hg.use h) (hl.use h) wide ig nd all miss win t).map ?_
    rintro _ _ (_|_) result <;> exact result
  · rintro _ _ (_|_) result
    · obtain ⟨t,ok⟩ := win.line act il large
      exact result t ok
    · exact result

end Checks
end SymbolicRank.Uniform
