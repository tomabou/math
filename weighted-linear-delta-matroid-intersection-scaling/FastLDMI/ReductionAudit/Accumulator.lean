import FastLDMI.ReductionAudit.Scalars

/-! # Budget every partial sum of a signed scan -/

namespace FastLDMI.ReductionAudit
open LDMI
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 450000

variable {K A B C D I : Type} {o : Ops K ℚ} {L : ℕ}

variable {f : A × I → ℚ} {x : A} {W : ℕ}

theorem partial_sums
    {q : Code o (fun v : A × ℚ × I => v.2.1 + f (v.1,v.2.2))}
    (h : ∀ i, Fits W (f (x,i)))
    (b : ∀ z i k, Fits k z → k+W ≤ L → Safe L q (x,z,i))
    {l : List I} {k : ℕ} {z : ℚ} (hz : Fits k z) (d : k + l.length * W ≤ L)
    {r : Execution ℚ} (e : Visits (fun w i t => q.Exec (x,w,i) t) l z r) :
    Visits (fun w i t => Annotated L q (x,w,i) t) l z r := by
  induction l generalizing z k r with
  | nil => exact e
  | cons i l ih =>
    rw [List.length_cons,Nat.succ_mul] at d
    rw [Visits] at e ⊢
    obtain ⟨a,t,u,v,rfl⟩ := e
    have hy : Fits (k+W) a.value := by
      rw [value u]
      exact hz.add (h i)
    exact ⟨a,t,b _ _ _ hz (by omega) u, ih hy (by omega) v,rfl⟩

theorem Safe.sum {p : Code o (fun _ : A => (0 : ℚ))}
    {q : Code o (fun v : A × ℚ × I => v.2.1 + f (v.1,v.2.2))}
    {d : Axis I} {k : LoopBound d} {s : Layout K ℚ ℚ}
    (a : Safe L p x) (h : ∀ i, Fits W (f (x,i)))
    (b : ∀ z i k, Fits k z → k+W ≤ L → Safe L q (x,z,i))
    (bound : d.len * W ≤ L) :
    Safe L (.scan d k s p q) x := by
  intro r e
  rw [Annotated]
  rw [Code.Exec] at e
  obtain ⟨u,v,hu,hv,rfl⟩ := e
  refine ⟨u,v,a hu,?_,rfl⟩
  have init : Fits 0 u.value := by rw [value hu]; exact Fits.zero
  exact partial_sums h b init (by rw [k.full,zero_add]; exact bound) hv

end FastLDMI.ReductionAudit
