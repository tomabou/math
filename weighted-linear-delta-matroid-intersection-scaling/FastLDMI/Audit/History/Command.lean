import FastLDMI.Audit.History.Profile
import FastLDMI.Audit.CallTree.Wire

/-! # Sum of price displacements on a checked physical transcript

Every event below is an existing physical request record. In particular
the displacement uses the actual previous and next price arrays, and the
list of commands is determined by the digit argument.
-/

namespace FastLDMI.Audit.History
open CallTree Numeric Numeric.Dispatch Signed
variable {V X K I : Type} [Fintype V] {t m R : ℕ}
    {E : Engine t m I K X} {x y : Node t m X}
    {l : List (Command E)} {i : Log E} {q : X → V → ℤ}

noncomputable section

def expense (q : X → V → ℤ) (c : Command E) :=
  jump (q c.source.raw) (q c.result)

def variation (q : X → V → ℤ) (l : List (Command E)) :=
  (l.map (expense q)).sum

def Seen (q : X → V → ℤ) (l : List (Command E)) (R : ℕ) : Prop :=
  ∀ c ∈ l, Box (q c.source.raw) R ∧ Box (q c.result) R

omit [Fintype V] in
theorem mono {M N : ℕ} {f : V → ℤ} (p : Box f M) (u : M ≤ N) : Box f N :=
  fun i => (p i).trans (Int.ofNat_le.mpr u)

omit [Fintype V] in
theorem Seen.mono {S : ℕ} (p : Seen q l R) (u : R ≤ S) : Seen q l S :=
  fun c h => ⟨History.mono (p c h).1 u,History.mono (p c h).2 u⟩

theorem along (p : Replay E x l y) (h : Box (q x.raw) R) :
    Box (q y.raw) ((R + variation q l : ℕ) : ℤ) ∧ Seen q l (R + variation q l) := by
  induction p generalizing R with
  | empty => exact ⟨h,by simp [Seen]⟩
  | @step c l z _ ih =>
    have b : Box (q c.target.raw) ((R + expense q c : ℕ) : ℤ) :=
      (jump_spec (q c.source.raw) (q c.result)).box h
    have k := ih b
    have v : R + variation q (c::l) = R + expense q c + variation q l := by
      simp [variation,Nat.add_assoc]
    rw [v]
    refine ⟨k.1,?_⟩
    intro d e
    rcases List.mem_cons.mp e with rfl|u
    · exact ⟨mono h (by omega),mono b (by omega)⟩
    exact k.2 _ u

theorem net (q : X → V → ℤ) (p : Replay E x l y) :
    jump (q x.raw) (q y.raw) ≤ variation q l := by
  induction p with
  | empty => rw [jump_self]; exact Nat.zero_le _
  | @step c l z _ ih =>
    have w := triangle (q c.source.raw) (q c.target.raw) (q z.raw)
    exact w.trans (Nat.add_le_add_left ih _)

theorem transcript (r : CallTree.Digit E x y i)
    (h : Box (q x.raw) R) :
    let B := R + variation q (commands i)
    Box (q y.raw) B ∧ Seen q (commands i) B := along r.replay h

end
end FastLDMI.Audit.History
