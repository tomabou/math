import UTinyTests

/-!
# The two short scans

Decoding a tuple and rejecting repetitions takes only a bounded amount
of index work. Each accepted tuple is tried at most once per scan, and
only the successful tuple needs to survive a scan.
-/
open Fintype RankTwo.Interaction
set_option autoImplicit false
namespace SymbolicRank.Uniform
open ShortProbe

variable {I F : Type} [DecidableEq I] [Ix I]

/-- The generic scan counts down. Reverse the addresses here so that
padding is visited first. Thus a one-block scalar can be found before
examining the longer probes. -/
def ShortProbe.paddingFirst (J : Type) [Ix J] : Ix J where
  size := Ix.size J
  equiv := (Ix.equiv (I := J)).trans Fin.revPerm

namespace Job

def tinyScalarTrial (r : Network I) (G : Fin 42 → Slot) (a : Five I) :
    Job (Option (Five I)) :=
  if (nodes (quint a)).Nodup then do
    let ok ← tinyScalarAt r (vector 0 G (quint a)) (nodes (quint a))
    return if ok then some a else none
  else pure none

def tinyScalars (r : Network I) (G : Fin 42 → Slot) :=
  letI := paddingFirst (Five I)
  scan (tinyScalarTrial r G)

def tinyEdgeTrial (r : Network I) (G : Fin 42 → Slot) (a : Directed I) :
    Job (Option (Directed I)) :=
  if (a.1 :: a.2.1 :: nodes (triple a.2.2)).Nodup then do
    let f ← tinyPairAt r (vector 0 G (triple a.2.2)) (nodes (triple a.2.2)) a.1 a.2.1
    return if !f.old && f.edge then some a else none
  else pure none

def tinyDirected (r : Network I) (G : Fin 42 → Slot) :=
  scan (tinyEdgeTrial r G)

end Job

namespace Checks
variable [Fintype I] [Field F] [Height F] [DecidableEq F]
    {N b L : ℕ} {s : Tape F} {r : Network I} {p : Net I F}
    {G : Fin 42 → Slot} {g : Fin 42 → F}

theorem tinyScalars (hn : card I ≤ N) (hp : s.Net r p b) (hg : s.Vec G g L)
    (wide : tinyWidth L ≤ b) :
    Checks s (Job.tinyScalars r G) (scalarFee N) (Tiny.localHeight b)
      (fun _ ans => match ans with
      | some a => scalar p g a
      | none => ∀ a, ¬ scalar p g a) := by
  unfold Job.tinyScalars
  letI := paddingFirst (Five I)
  refine ((scan (s := s) (c := singleFee) (H := Tiny.localHeight b)
    (P := fun _ a => scalar p g a) (fail := fun a => ¬ scalar p g a)
    (f := Job.tinyScalarTrial r G) ?_).mono (scalar_bound hn) le_rfl).map (by
      rintro _ _ (_|_) e <;> exact e)
  intro a t h
  unfold Job.tinyScalarTrial
  by_cases nd : (nodes (quint a)).Nodup
  · rw [if_pos nd]
    have hz := ((hg.probe (quint a)).use h).mono (show L+1 ≤ b by unfold tinyWidth at wide; omega)
    refine (tinyScalarAt (hp.use h) hz _ (quint_length a) (on _ _)).bind'
      (d := 0) le_rfl le_rfl ?_
    rintro u _ (_|_) test
    · exact .done (fun ok => Bool.false_ne_true (test.mpr ok.2))
    · exact .done ⟨nd,test.mp rfl⟩
  · rw [if_neg nd]
    exact .done (fun ok => nd ok.1)

theorem tinyDirected (hn : card I ≤ N) (hp : s.Net r p b) (hg : s.Vec G g L)
    (wide : tinyWidth L ≤ b) :
    Checks s (Job.tinyDirected r G) (directedFee N) (Tiny.localHeight b)
      (fun _ ans => match ans with
      | some a => edge p g a
      | none => ∀ a, ¬ edge p g a) := by
  unfold Job.tinyDirected
  refine ((scan (s := s) (c := singleFee) (H := Tiny.localHeight b)
    (P := fun _ a => edge p g a) (fail := fun a => ¬ edge p g a)
    (f := Job.tinyEdgeTrial r G) ?_).mono (directed_bound hn) le_rfl).map (by
      rintro _ _ (_|_) e <;> exact e)
  intro a t h
  unfold Job.tinyEdgeTrial
  by_cases nd : (a.1 :: a.2.1 :: nodes (triple a.2.2)).Nodup
  · rw [if_pos nd]
    have hz := ((hg.probe (triple a.2.2)).use h).mono
      (show L+1 ≤ b by unfold tinyWidth at wide; omega)
    refine (tinyPairAt (hp.use h) hz _ (triple_length a.2.2) (on _ _) a.1 a.2.1).bind'
      (d := 0) le_rfl le_rfl ?_
    intro u _ f test
    have neg : (!f.old) = true ↔ ¬ (p.H a.1 a.2.1 ≠ 0) := by
      rw [← test.1]
      cases f.old <;> decide
    have hit : (!f.old && f.edge) = true ↔ edge p g a := by
      simp only [Bool.and_eq_true,neg,not_ne_iff,test.2.1,edge,nd,true_and]
    by_cases ok : (!f.old && f.edge) = true
    · simp only [if_pos ok]
      exact .done (hit.mp ok)
    · simp only [if_neg ok]
      exact .done (fun v => ok (hit.mpr v))
  · rw [if_neg nd]
    exact .done (fun ok => nd ok.1)

end Checks
end SymbolicRank.Uniform
