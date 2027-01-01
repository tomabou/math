import WLMI.PivotBits.TraceInner
import WLMI.PivotBits.TraceStatic

/-! # Actual compiled augmentations and the full outer fallback loop -/
set_option Elab.async false
noncomputable section
namespace WLMI.PivotBits.TraceCheck
open WLMI.Twin WLMI.History WLMI.BodyHeight WLMI.Model WLMI.Height
variable {k r n b : ℕ} {x : V} {a c h t : Twin.Tree}
variable {D F : Tab ℚ r n}

theorem chosen {A : Type} (q : Link A A) (v : V) (u : Option A)
    (hh : plain h = true) (hc : plain c = true) (ha : plain a = true)
    (hv : out h x = v) (hg : out c v = (Twin.opt q).repr u)
    (ht : ∀ z, OK k t (.prod x (q.repr z))) :
    OK k (.option (.seq h c) a t) x := by
  apply opt (seq (free hh) (free hc)) (free ha)
  intro y hy
  rw [out_seq,hv,hg] at hy
  cases u with
  | none => contradiction
  | some z =>
    change some (q.repr z) = some y at hy
    cases hy
    exact ht z

abbrev findIn (r n : ℕ) := Twin.pair (tables r n) (Twin.pair (weight n) (costs r))
abbrev roundIn (r n : ℕ) := Twin.pair (weight n) (best r n)

theorem aug (z : Build.AugIn ℚ r n) (hz : Solver.From D F z.2.1)
    (hd : Table rational (Matrix.of D) b) (hf : Table rational (Matrix.of F) b) :
    OK (budget rational r b) (tree (Build.augCode (K:=ℚ) (r:=r) (n:=n)).program)
       ((augIn r n).repr z) := by
  apply chosen (path r n) ((findIn r n).repr (z.2.1,z.1,z.2.2)) (WLMI.search z.2.1 z.1 z.2.2)
  · rfl
  · exact search
  · rfl
  · simplifyOut
    rfl
  · exact repr (p:=Build.searchCode (K:=ℚ) (r:=r) (n:=n))
      (Twin.Proofs.WLMI.Model.Build.searchCode (base (@Eq ℚ))) (z.2.1,z.1,z.2.2)
  · intro pl
    exact walk z pl hz hd hf

theorem pipe (v : V) (hh : plain h = true) (hv : out h x = v)
    (ht : OK k t v) : OK k (.seq h t) x := by
  apply seq (free hh)
  rw [hv]
  exact ht

theorem round (z : Build.RoundIn ℚ r n) (hz : Solver.From D F z.2.1.1)
    (hd : Table rational (Matrix.of D) b) (hf : Table rational (Matrix.of F) b) :
    OK (budget rational r b) (tree (Build.roundCode (K:=ℚ) (r:=r) (n:=n)).program)
       ((roundIn r n).repr z) := by
  apply opt
  · apply pipe ((augIn r n).repr (z.1,z.2.1))
    · rfl
    · simplifyOut
      rfl
    · exact aug (z.1,z.2.1) hz hd hf
  · exact free rfl
  · intro _ _
    exact free rfl

theorem cycle (z : Build.RoundIn ℚ r n) :
    (out (tree (Build.roundCode (K:=ℚ) (r:=r) (n:=n)).program) ((roundIn r n).repr z)).out =
      (roundStep z.1 z.2).map (best r n).repr (outputLink r n).repr := by
  have he := repr (p:=Build.roundCode (K:=ℚ) (r:=r) (n:=n))
    (Twin.Proofs.WLMI.Model.Build.roundCode (base (@Eq ℚ))) z
  exact (congrArg Value.out he).trans (asSum _)

theorem peak : plain (tree (Build.peakCode (K:=ℚ) (n:=n)).program) = true := by
  unfold Build.peakCode Build.limit Build.fold
  simp only [id,tree,plain]
  rw [cast_program]
  · rfl
  · funext x
    simp only [max_def]

theorem start :
    plain (tree (Build.startCode (K:=ℚ) (r:=r) (n:=n)).program) = true := by
  apply cat
  · apply fork
    · rfl
    · apply cat
      · rfl
      · exact peak
  · rfl

theorem opening (p : Input ℚ r n) :
    out (tree ((Build.startCode (K:=ℚ) (r:=r) (n:=n)).pair (Build.vacantCode (n:=n) (r:=r))).program)
      ((inputLink ℚ r n).repr p) =
    (best r n).repr (WLMI.start p.1 p.2.1 p.2.2,vacant r n) := by
  have he := repr (p:=Build.startCode (K:=ℚ) (r:=r) (n:=n))
    (Twin.Proofs.WLMI.Model.Build.startCode (base (@Eq ℚ))) p
  have ha := repr (p:=Build.vacantCode (K:=ℚ) (X:=Input ℚ r n) (r:=r) (n:=n))
    (Twin.Proofs.WLMI.Model.Build.vacantCode (base (@Eq ℚ)) (inputLink ℚ r n)) p
  simp only [Build.pair,tree,out_pair]
  exact congrArg₂ Value.prod he ha

/-- All nonlinear instructions in the complete fallback execution. -/
theorem fallback (p : Input ℚ r n) (hd : Table rational (Matrix.of p.1) b)
    (hf : Table rational (Matrix.of p.2.1) b) :
    OK (budget rational r b) (tree (deterministic ℚ r n)) (inputValue p) := by
  rw [← input_repr]
  apply opt
  · apply via (best r n).repr (outputLink r n).repr (roundStep p.2.2)
      (fun u => Solver.From p.1 p.2.1 u.1.1) (fun u => (roundIn r n).repr (p.2.2,u))
      (WLMI.start p.1 p.2.1 p.2.2,vacant r n) (Solver.origin _ _ _)
    · intro u v hu he
      exact hu.round he
    · apply fork; exact start; rfl
    · exact opening p
    · rfl
    · intro u
      simplifyOut
      rfl
    · intro u hu
      exact round (p.2.2,u) hu hd hf
    · intro u
      exact cycle (p.2.2,u)
  · exact free rfl
  · intro _ _
    exact free rfl

theorem deterministic_trace (p : Input ℚ r n) :
    ∀ e ∈ (observe (tree (deterministic ℚ r n)) (inputValue p)).events,
      charge e.1 e.2 ≤ 2^(r*(matrixBits p.1 p.2.1+r)) := by
  obtain ⟨hd,hf⟩ := inputTables (Matrix.of p.1) (Matrix.of p.2.1)
  exact fallback p hd hf

end WLMI.PivotBits.TraceCheck
