import FastLDMI.Global.Finder.RequestCode

/-! # Keeping the actual procedures in the existence theorem -/

namespace FastLDMI.Global.Finder

/-- The extra predicate allows the application to specify the concrete
source code, e.g. by requiring equality with a fixed procedure after
instantiation of its finite table parameters. -/
def Tied.Supplies (P : Tied.Compiler → Prop) : Prop :=
  ∀ (ε : ℝ), 0 < ε → ∀ h : ℕ → ℕ, Series h 0 → (∀ n, 0 < n → 0 < h n) →
    ∃ p : Tied.Compiler, P p ∧ p.Valid ε h

def Compressed.Supplies (P : Compressed.Catalog → Prop) : Prop :=
  ∀ (ε : ℝ), 0 < ε → ∃ p c, P p ∧ Compressed.Uniform p c ε

theorem Tied.free (p : Tied.Compiled) : Tied.Supplies (fun _ => True) := by
  intro ε e h g m
  obtain ⟨k,v⟩ := p ε e h g m
  exact ⟨k,trivial,v⟩

theorem Compressed.free (p : Compressed.Available) :
    Compressed.Supplies (fun _ => True) := by
  intro ε e
  obtain ⟨k,c,v⟩ := p ε e
  exact ⟨k,c,trivial,v⟩

end FastLDMI.Global.Finder
