import GMP.Shortcut.Prices

/-!
# Adding up exactly the tests that actually ran

The formula at a stage has only two possibilities. Either its single
charge is final, or it precedes the charges for the remaining stages.
A separate argument accounts for the continuation once on a complete
miss and never on an earlier success.
-/

namespace GMP.Shortcut

open GMP.Execution

def charges (fs : List Check) (x : GMP.Input) :=
  (inspect fs x).parts.map List.length

def step (f : Check) (x : GMP.Input) (current : ℕ) (later : List ℕ) : List ℕ :=
  if (f.eval x).1.2 then [current] else current :: later

private theorem cons (f : Check) (fs : List Check) (x : GMP.Input) (c : ℕ)
    (v : Answer) (b : Bool) (same : (f.eval x).1 = ((x,v),b))
    (price : (f.eval x).2.length + 2 = c) :
    charges (f :: fs) x = step f x c (charges fs x) := by
  rw [charges,inspect,step]
  generalize f.eval x = a at same price ⊢
  obtain ⟨⟨⟨y,w⟩,d⟩,es⟩ := a
  have eq : y = x := congrArg (fun t => t.1.1) same
  subst y
  cases d <;> simp [charges,show es.length + 2 = c from price]

variable {n m : ℕ} (G : Instance (Fin n) (Fin m))

theorem account {f : Check} {fs : List Check} {c : ℕ} {more : List ℕ}
    (ok : Admissible f)
    (price : (f.eval (GMP.encode G)).2.length + 2 = c)
    (tail : charges fs (GMP.encode G) = more) :
    charges (f :: fs) (GMP.encode G) = step f (GMP.encode G) c more := by
  obtain ⟨_,h⟩ := ok
  obtain ⟨_,_,_,out,_⟩ := h n m G
  rw [cons f fs _ c _ _ out price,tail]

def later (p : GraphicCode) (x : GMP.Input) : Outcome → ℕ
  | .inl _ => 0
  | .inr _ => (p.eval x).2.length

theorem pieces {fs : List Check} (ok : ∀ f ∈ fs, Admissible f) (p : GraphicCode)
    {z : Log Answer} (run : (compile fs p).Executes (GMP.encode G) z) :
    z.2.length = (charges fs (GMP.encode G)).sum +
      later p (GMP.encode G) (inspect fs (GMP.encode G)).answer := by
  have good := result G ok
  have eq := (Code.executes_iff ..).mp run
  rw [execution,← inspect_spec] at eq
  rw [← inspect_spec] at good
  subst z
  unfold charges
  generalize inspect fs (GMP.encode G) = r at good ⊢
  rcases r with ⟨a|x,parts⟩
  · simp [finish,Readout.total,later,List.length_flatten]
  have same : x = GMP.encode G := good.1
  subst x
  simp [finish,Readout.total,later,List.length_flatten]

end GMP.Shortcut
