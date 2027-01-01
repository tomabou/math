import FastLDMI.Adapt.Paid

/-!
# Visiting the preceding stages on a fresh row

Rows are copied to local scratch before this procedure. The update to
the stage array is one write at the current index.
-/

namespace FastLDMI.Adapt

open Matrix Finset LDMI Polar Polar.Frontier MM MM.Schur TimeSplit Sweep
open scoped Matrix
noncomputable section

variable {cutoff : Bool}
variable {K : Type} [Field K] {m n k r p H u M N : ℕ} {d : Bank} {C ε : ℝ}
  {i j b : Fin n} {t s : Fin k} {f g x y : Fin n → K}
  {q : Fin n → ℤ} {ℓ : Fin k → ℤ} {Z : Zones k n}
  {X Y V : Rect K k n}
variable {a : Stage K n} {w v : Fin k → Stage K n} {o : Output K k n}

def advance (o : Output K k n) (t : Fin k) (a : Stage K n) (r : Fin n → ℤ) :
    Output K k n :=
  ⟨Function.update o.step t a,r⟩

theorem Done.advance {r : Fin n → ℤ} (e : Done cutoff X Z ℓ q o t.val)
    (b : AtRow cutoff (travel o.step (X t) t.val) o.final (Z t) (ℓ t) a)
    (c : r = a.pay o.final) :
    Done cutoff X Z ℓ q (Adapt.advance o t a r) (t.val+1) := by
  let w := Function.update o.step t a
  have u (j : ℕ) (y : j ≤ t.val) (i : Fin k) (z : i.val < j) :
      w i = o.step i := Function.update_of_ne (by omega) ..
  refine ⟨?_,?_⟩
  · intro i z
    change AtRow cutoff (trace Stage.act w (X i) i.val) (trace Stage.pay w q i.val)
      (Z i) (ℓ i) (w i)
    rw [trace_agree (u i.val (by omega)),trace_agree (u i.val (by omega))]
    by_cases h : i = t
    · subst i
      rw [show w t = a from Function.update_self ..]
      rwa [e.last] at b
    · rw [u t.val le_rfl i (by omega)]
      exact e.row i (by omega)
  · change r = trace Stage.pay w q (t.val+1)
    rw [trace_step,show w t = a from Function.update_self ..,trace_agree (u _ le_rfl),c,e.last]

variable [DecidableEq K]

def rewind (w : Fin k → Stage K n) (x : Fin n → K) :
    ℕ → Result (Fin n → K)
  | 0 => ⟨x,1+1⟩
  | p+1 =>
    let y := rewind w x p
    if h : p < k then
      let z := localRun (w ⟨p,h⟩) y.value
      ⟨z.value,1+1+1+y.cost+1+1+1+2+1+z.cost⟩
    else ⟨y.value,1+1+1+y.cost+1+1+1⟩

theorem rewind_spec (e : Done cutoff X Z ℓ q o m) (r : Ordered Z) (h : Z.Support X)
    (y : p ≤ m) (u : p ≤ t.val) :
    (rewind o.step (X t) p).value = travel o.step (X t) p ∧
    (rewind o.step (X t) p).cost ≤ 2+24*p+12*costUntil o.step Z t p := by
  induction p with
  | zero => exact ⟨rfl,by simp [rewind]⟩
  | succ p ih =>
    let i : Fin k := ⟨p,by omega⟩
    obtain ⟨x,b⟩ := ih (by omega) (by omega)
    have a := e.row i y
    have z := local_spec (s:=i) a.valid (e.scoped r h y) a.zone
      (e.active (t:=t) r h (p:=p) (by omega) (by omega))
    have f : costUntil o.step Z t (p+1) =
        costUntil o.step Z t p + work o.step Z i t :=
      first_succ _ i
    have d : travel o.step (X t) (p+1) = (o.step i).act (travel o.step (X t) p) :=
      trace_step _ _ _ i
    rw [rewind]
    simp only [dif_pos (show p < k by omega),x,d,f]
    exact ⟨z.1,by have b₁ := z.2; dsimp only [i] at b₁ ⊢; omega⟩

end
end FastLDMI.Adapt
