import GMP.Execution.Log

/-! # Finite traces of both loop forms -/

namespace GMP.Execution

open GMP.Cost

variable {F X Y Z W : Type} [Field F] [DecidableEq F]

def repeatFrom (body : ℕ × X → Log X) : ℕ → ℕ → X → Log X
  | 0, _, x => (x,[.guard])
  | n+1, i, x =>
    let y := body (i,x)
    let z := repeatFrom body n (i+1) y.1
    (z.1,.guard :: (y.2 ++ .arithmetic :: z.2))

def stopFrom (body : ℕ × X → Log (X × Bool)) : ℕ → ℕ → X → Log X
  | 0, _, x => (x,[.guard])
  | n+1, i, x =>
    let y := body (i,x)
    if y.1.2 then (y.1.1,.guard :: (y.2 ++ [.guard]))
    else
      let z := stopFrom body n (i+1) y.1.1
      (z.1,.guard :: (y.2 ++ .guard :: .arithmetic :: z.2))

theorem repeat_eq (body : ℕ × X → Log X) (n i : ℕ) (x : X) :
    erase (repeatFrom body n i x) =
      Cost.loopFrom (fun k a => erase (body (k,a))) n i x := by
  induction n generalizing i x with
  | zero => rfl
  | succ n ih =>
    rw [repeatFrom,Cost.loopFrom]
    dsimp only [erase_val]
    rw [← ih]
    simp only [erase,List.length_cons,List.length_append,Prod.mk.injEq,true_and]
    omega

theorem stop_eq (body : ℕ × X → Log (X × Bool)) (n i : ℕ) (x : X) :
    erase (stopFrom body n i x) =
      Cost.untilFrom (fun k a => erase (body (k,a))) n i x := by
  induction n generalizing i x with
  | zero => rfl
  | succ n ih =>
    rw [stopFrom,Cost.untilFrom]
    dsimp only [erase_val]
    generalize body (i,x) = a
    obtain ⟨⟨u,flag⟩,t⟩ := a
    cases flag
    · dsimp only [erase]
      have recEq := ih (i+1) u
      dsimp only [erase] at recEq
      rw [← recEq]
      simp
      omega
    simp [erase]

end GMP.Execution
