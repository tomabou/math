import UTinyLines

/-!
# Decision in the translated network

A round stops with vanishing or a scalar hit. Its only other outcome
is a regular shift that preserves activity and strictly decreases the
number of missing interactions. The long line search occurs at most
once in this round.
-/
open Fintype RankTwo.Interaction
set_option autoImplicit false
namespace SymbolicRank.Uniform
open ShortProbe
variable {I F : Type} [DecidableEq I] [Ix I] {q : ℕ}

inductive ShortProbe.Action (I : Type) where
  | absent
  | hit (v : I → Slot)
  | shift (v : I → Slot)

def Job.tinyRound (r : Network I) (G : Fin 42 → Slot) (T : Fin q → Slot) :
    Job (Action I) := do
  match ← tinyScalars r G with
  | some a => return .hit (vector 0 G (quint a))
  | none =>
    match ← tinyDirected r G with
    | none => return .absent
    | some w =>
      match ← tinyLines r G T w with
      | none => return .absent
      | some v => return .shift v

variable [Fintype I] [Field F] [Height F]

def ShortProbe.RoundOK (p : Net I F) (A : List I) (L : ℕ) (u : Tape F) :
    Action I → Prop
  | .absent => ¬ p.N (support A)
  | .hit v => ∃ x, u.Vec v x (tinyWidth L) ∧ p.ScalarTest x
  | .shift v => ∃ x, u.Vec v x (tinyWidth L) ∧ p.Advance A x

namespace Checks
variable [DecidableEq F] [Infinite F] {N b L : ℕ}
    {s : Tape F} {r : Network I} {p : Net I F} {A : List I}
    {G : Fin 42 → Slot} {g : Fin 42 → F} {T : Fin q → Slot} {l : Fin q → F}

private theorem pad_le (L : ℕ) : L+1 ≤ tinyWidth L := by unfold tinyWidth; omega

theorem tinyRound (hn : card I ≤ N) (qbound : q ≤ 256*(N+1)^3)
    (large : Net.gridLimit I < q) (hp : s.Net r p b) (hg : s.Vec G g L)
    (hl : s.Vec T l L) (wide : tinyWidth L ≤ b) (ig : Function.Injective g)
    (il : Function.Injective l) (nd : A.Nodup) (all : ∀ i, i ∈ A) (act : p.Active) :
    Checks s (Job.tinyRound r G T) (roundFee N) (Tiny.localHeight b) (RoundOK p A L) := by
  unfold Job.tinyRound roundFee
  refine (tinyScalars hn hp hg wide).bind' (d := directedFee N + linesFee N) le_rfl le_rfl ?_
  rintro t st (_|a) sc
  · refine (tinyDirected hn (hp.use st) (hg.use st) wide).bind' (d := linesFee N) le_rfl le_rfl ?_
    rintro u tu (_|w) ed
    · exact .done (exhausted nd act ig sc ed)
    · refine (tinyLines hn qbound large (hp.use (st.trans tu)) (hg.use (st.trans tu))
        (hl.use (st.trans tu)) wide ig il nd all act sc ed).bind' (d := 0)
        (Nat.add_zero _).le le_rfl ?_
      rintro _ _ (_|_) result
      · exact False.elim result
      · exact .done result
  · exact .done ⟨_,((hg.probe (quint a)).use st).mono (pad_le L),sc.2⟩

end Checks
end SymbolicRank.Uniform
