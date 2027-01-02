import NR15.Tier.Inside
import NR15.Tier.Ownership

/-! Read a single star as a signed ordinary parity instance.
The submatrix, dual and all wire colours are inherited from the
globally compiled board. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Sector
open NR53 NR53.Phys NR53.Skew Classical Matrix Finset
variable {F I E V : Type} [Field F] [Fintype V] [Fintype E]
  [Fintype I] [DecidableEq V] [DecidableEq I]
  {T : Board F I E V} {D : Trail V} {a root : I → I} {z s u : I → ℤ}
  {M : Matrix I I F → Matrix I I F} {j : I} {p r h : ℕ}
  {A : Mat F r p} {J : Selection p} {w : Fin p → ℤ}
  {f : Fin p × Bool ↪ I} {d : Fin h ↪ Option E}

abbrev Places (p h : ℕ) := Terminal (Fin p × Bool) (Fin h)
def localTable (T : Board F I E V) (z : I → ℤ) (f : Fin p × Bool ↪ I)
    (d : Fin h ↪ Option E) : Table F p h (Places p h) :=
  (book (T.finish z 0) f d).read (Equiv.refl _) (Equiv.refl _)

def localTrail (T : Board F I E V) (z : I → ℤ) (f : Fin p × Bool ↪ I)
    (d : Fin h ↪ Option E) (D : Trail V) :=
  trail (T.finish z 0) f d (D.extend (T.dark z) 1)

variable (q : Owned T a j f d) (c : T.Sound D s u root a z M)
include q c

theorem interior
    (color : ∀ i k, a i = a k → z i % 2 = z k % 2)
    (side : ∀ i, s (f i) = basisSide J i)
    (paired : ∀ i k, pairTag i = pairTag k → root (f i) = root (f k))
    (different : ∀ i k, root (f i) = root (f k) → i.1 = k.1)
    (fee : ∀ i, u (f (i,false)) + u (f (i,true)) = if i ∈ J then -(2*w i) else 2*w i)
    (bases : ∀ K, NonsingularOn (M 0) (f '' exchanged J K) ↔ CompletePairs A K) :
    (localTable T z f d).Interior (localTrail T z f d D) A J w := by
  have b := c.colors (B:=0) ⟨Alt.zero,fun _ _ h => (h rfl).elim⟩ color
  have g := projected (q.closed c) b side paired
  refine ⟨g.reindex (Equiv.refl _) (f:=Equiv.refl _) (fun _ => rfl) (fun _ _ t => t),
    fun _ => g.row_one _,?_,fun x => c.even_finish 0 (send (T.finish z 0) f d x),?_⟩
  · intro i
    exact (c.pairFee _ _ (f.injective.ne (by simp)) (paired (i,false) (i,true) rfl)).trans (fee i)
  intro K
  have empty : (T.finish z 0).keepAt ∅ := by
    rw [c.terminal Alt.zero _ (fun _ _ _ => Iff.rfl)]
    exact fun x h _ => funext fun i => h i (Set.notMem_empty i)
  have sat : Board.Saturated root (f '' exchanged J K) := by
    have e (x y : I) (b : root x = root y) (h : x ∈ f '' exchanged J K) :
        y ∈ f '' exchanged J K := by
      obtain ⟨i,t,rfl⟩ := h
      obtain ⟨k,rfl⟩ := (q.original _).mpr
        ((c.cover _ _ b.symm).trans ((q.original _).mp (Set.mem_range_self i)))
      exact ⟨k,by unfold exchanged at t ⊢; simp only [Set.mem_ofPred_eq,different _ _ b] at t; exact t,rfl⟩
    exact fun _ _ r => ⟨e _ _ r,e _ _ r.symm⟩
  unfold localTable FieldBook.keepAt
  rw [FieldBook.read_keep,show (Equiv.refl _) '' exchanged J K = exchanged J K from Set.image_id _]
  exact (regular b.alt (q.isolated c) empty _).trans ((c.terminal Alt.zero _ sat).trans (bases K))

end NR15.Tier.Sector
