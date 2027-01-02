import NR15.Domino.Join

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Contact


open NR53 NR53.Skew NR53.Skew.Hubs NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Fold Matrix Finset NR15.Flag
open NR53.Phys NR53.Front NR53.Branched NR53.Branched.Restart NR53.Phase
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m r p h : ℕ} {A : Mat F r p}
  {J K : Selection p} {S T : Selection r} {w : Fin p → ℤ} {L : Prices r h}
  {a : Layout p S n} {τ : Reprice.Task (Ordinary.Name p S) m}
  {C B : Matrix (Fin n) (Fin n) F} {s : Fin n → Bool} {i j : Fin n}
  {Z : ℕ → Fin n → F} {π : Aux.Table F} {I : Type*} {δ : ℝ}
  {e : Fin m ↪ Fin n} {c : Mem F} {v : Addr} {l u : Ordinary.Answer}
  {z : Depot F} {x : Tableau F} {d : ℕ} {d₀ : Packing.IndexStack F}


set_option maxHeartbeats 1100000 in
theorem bridge {b : Layout p T m} (f : Branched.Full A w L J S l (z,x,v) d₀)
    (k : Still z x) (c : Masks u K T) (t : Tight A w L J S K T)
    (y : Branched.Sheet F) (r₀ : y = sheet r p z v l u x)
    (l₀ : z.1.1.1.1.1 = n) (g : Names a v)
    (l₁ : (resume y).1.1.1.1.1.1.1 = m) (s : Names b (resume y).1.2.2) :
    ∃ e, Wires y a b (J ∆ K) e := by
  subst n
  subst y
  obtain ⟨a',B,e,g',u',q⟩ := ports_all f k c t
  cases namesUnique g' g
  exact u'.join t.sub q l₁ s

theorem Wires.support {b : Layout p T m} {y : Branched.Sheet F}
    (u : Wires y a b J e) (k : Aux.Supported π Z (Set.range a.leg \ a.domain J T))
    (v : (out y π).1 = π.1) :
    Aux.Supported (out y π) (restrict F e ∘ Z) (Set.range b.leg) := by
  intro i q j g
  rw [Aux.width,v] at q
  obtain ⟨l,t⟩ := (k i q (e j) g).1
  exact ⟨l,e.injective ((u.leg _).trans t)⟩


end NR15.Contact
