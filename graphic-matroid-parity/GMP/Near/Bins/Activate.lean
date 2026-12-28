import GMP.Near.Bins.Launch

/-!
# Adding the persistent assertion cache to the state
-/

namespace GMP.Near.Bins

open GMP.Cost

variable {E : Type}

def withCache (g : Graph) (L : ℕ) (y : Run (Backend E)) : Run (Active E) :=
  Cost.bind (Union.install (g,L)) fun a => ((g,y.1,a),y.2)

private theorem fund {C K Q M H y b t f : ℕ}
    (main : y+b ≤ Q+K*M) (cache : t+f ≤ 9+(3+6*C)*H) (room : H+1 ≤ M) :
    t+y+1+(b+f) ≤ Q+(K+13+6*C)*M := by
  have := Nat.mul_le_mul_left (3+6*C) (show H ≤ M by omega)
  simp only [Nat.add_mul] at this cache ⊢
  omega

variable {x : Epoch} {R : Rule x} {S : Snapshot E} {N : Network} {A B K P Q : ℕ}

theorem withCache_spec (C : ℕ) (h : Labels (file x.1) N.g)
    (y : Run (Backend E)) (ready : Present R S A B y.1)
    (time : y.2+backendBank S A B y.1 ≤ Q+K*effort x R.copies P) :
    let z := withCache N.g R.copies y
    Online N R S A B z.1 ∧ z.2+balance S A B C z.1 ≤
      Q+(K+13+6*C)*effort x R.copies P := by
  obtain ⟨d,r,f,made,valid⟩ := ready
  obtain ⟨stored,pay⟩ := Union.install_spec (scene N R S d r f A B) C
  refine ⟨⟨rfl,d,r,f,made,valid,stored⟩,?_⟩
  have eq : Union.slots N.g R.copies = R.copies*heads x := by rw [Union.slots,heads,h.count]
  simp only [scene] at pay
  rw [eq] at pay
  exact fund time pay (effort_headers x R.copies P)

theorem activate_spec (g : Gate E) (A B C : ℕ) :
    ∃ K, ∀ (N : Network) s S c (m : Memory E) (R : Rule (home m,c)) P,
      Primed s S c m → Correct (home m,c) → Testing R S g P → Labels s N.g →
      let z := activate g ((N.g,R.copies),c,m)
      Online N R S A B z.1 ∧ payload z.1 = m.1.2 ∧
      z.2+balance S A B C z.1 ≤ memoryBank S A m+K*effort (home m,c) R.copies P := by
  obtain ⟨K,work⟩ := launch_spec g A B
  refine ⟨K+13+6*C,?_⟩
  intro N s S c m R P h ok test labels
  obtain ⟨ready,eq,pay⟩ := work s S c m R P h ok test
  have tag : Labels (file (home m)) N.g := h.file.symm ▸ labels
  obtain ⟨live,time⟩ := withCache_spec C tag _ ready pay
  exact ⟨live,eq,time⟩

end GMP.Near.Bins
