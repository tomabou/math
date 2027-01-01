import FastLDMI.Crag.Folio

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Crag
open Global.Finder Arms Polar Gale Shoal Reef
noncomputable section

variable {U V K : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V] [Field K]
    {i j k p : U} {x y : U → K} {z : V} {g : V → K} {q : U → ℤ} {S : Slots U}
    {s t d : Finset V} {A X Y : Site V K} {N β b n : ℕ}

variable {C : Context U V K} {L : Ledger U V K} {P Z R : List (Ink U V K)}
    {e u : Ink U V K}


/-- The one-time price of allocating coefficient arrays depends on the
*actual* number of output intervals. Its global bound follows from their
strict separation in the final record. -/
def Provided (C : Context U V K) (A : Site V K) (p : Pulse (Folio U V K))
    (c N b n : ℕ) :=
  ∃ L, Carries C A L p.val c N b n ∧ p.time ≤ c*(b+L.rods.length)*N

theorem Provided.mono {p : Pulse (Folio U V K)} {c c' b' N' n' : ℕ}
    (s : Provided C A p c N b n) (h : c ≤ c') (j : N ≤ N') (e : b ≤ b') (w : n ≤ n') :
    Provided C A p c' N' b' n' := by
  obtain ⟨l,y,m⟩ := s
  exact ⟨l,y.mono h j e w,m.trans (Nat.mul_le_mul (Nat.mul_le_mul h (Nat.add_le_add_right e _)) j)⟩


end
end FastLDMI.Crag
