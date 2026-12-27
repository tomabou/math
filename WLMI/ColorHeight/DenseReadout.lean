import WLMI.ColorHeight.MachineRank

/-! # Testing and reading dense price corrections

The correction checks and the fallback both run on arbitrary data. Only
the rank table, its selected tail and the sampled vector have size hypotheses.
-/
noncomputable section
namespace WLMI.ThreadBits.Dense
open WLMI.History WLMI.Height WLMI.Flag WLMI.BodyHeight
open WLMI.Twin (tree vec same)
variable {K : Type} [Field K] [DecidableEq K] (C : Machine K)
variable {n m b j t k l : ℕ} {price : ℕ → ℕ}

abbrev weights (n : ℕ) := vec (Fin n) (same (A:=ℝ))
abbrev ranks (n : ℕ) := vec (Color (Fin n)) (same (A:=ℝ))
abbrev amounts (n : ℕ) := Twin.pair (ranks n) (Twin.pair (ranks n) (ranks n))
abbrev memo (n : ℕ) := Twin.pair (colors n) (amounts n)
abbrev message (n l : ℕ) := Twin.pair (vec (Fin l) C.link)
  (Twin.pair (family C n) (Twin.pair (weights n) (Twin.pair (colors n) (same (A:=ℝ)))))
abbrev bundle (n m : ℕ) := Twin.pair (family C (n+m))
  (Twin.pair (memo n) (Twin.pair (weights (n+m)) (Twin.pair (colors (n+m))
  (Twin.pair (same (A:=ℝ)) (Twin.pair (same (A:=ℝ)) (vec (Fin m) C.link))))))
abbrev data (n m : ℕ) := Twin.pair (family C (n+m)) (Twin.pair (vec (Fin m) C.link)
  (Twin.pair (family C (n+m)) (Twin.pair (memo n) (Twin.pair (weights (n+m))
    (Twin.pair (same (A:=ℝ)) (Twin.pair (weights m) (weights m)))))))

private theorem cast_rule {X Y : Type} {f g : X → Y} {a : ℕ}
    (h : Model.Build K f a = Model.Build K g a) (p : Model.Build K g a) (he : f = g) :
    tree (h.mpr p).program = tree p.program := by
  subst f
  rfl

theorem rate_plain : PivotBits.TraceCheck.plain
    (tree (Flag.ratesCode (K:=K) (n:=n) (m:=m)).program) := by
  unfold Flag.ratesCode Model.Build.limit Model.Build.table Model.Build.share Model.Build.seq
  simp only [id,tree, PivotBits.TraceCheck.plain]
  rw [cast_rule]
  · rfl
  · funext x
    simp only [max_def]

theorem rate (D : Family K (n+m)) (p : Price n) :
    Runs C k (tree (Flag.ratesCode (K:=K) (n:=n) (m:=m)).program)
      (.prod ((family C (n+m)).repr D) ((ranks n).repr p))
      ((weights m).repr (Flag.rates D p)) := by
  refine ⟨?_,C.repr (p:=Flag.ratesCode (n:=n) (m:=m))
    (Twin.Proofs.WLMI.Flag.ratesCode C.link) (D,p)⟩
  exact C.free rate_plain

theorem filtered (L : Laws C) (A : Family K (n+m)) (x : Flag.Vec K m)
    (H : Family K (n+m)) (d : Memo n) (w : Wt (n+m)) (a : ℝ) (y z : Wt m)
    (hx : Letters C.g x j) (hj : j ≤ k)
    (hr : Ranks k d.2.1) (hy : Args (Priced k) ((weights m).repr y)) :
    C.safe k (tree (Height.Local.filteredCode (K:=K) (n:=n) (m:=m)).program)
      ((data C n m).repr (A,x,H,d,w,a,y,z)) := by
  apply C.branch
  · apply C.branch
    · apply Runs.use ((axes C n m).repr (H,d.1,x))
      · apply Runs.plain
        · rfl
        · threadOut C
          rfl
      · exact C.mono (complete C H d.1 x hx) hj
    · exact C.free rfl
    · exact C.free rfl
  · apply C.seq
    · exact C.free rfl
    · apply L.rank_shade (q:=n) (m:=m)
      · threadOut C
        exact hr.args
      · threadOut C
        exact hy
  · exact C.free rfl

end WLMI.ThreadBits.Dense
