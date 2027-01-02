import NR15.Root.Output

/-! The no-neutral hypothesis is inherited by any finite
triangular dictionary, even before the realized labels have
been substituted. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Slots
open NR53 Finset
open scoped symmDiff
variable {F J M : Type} [Field F] [AddCommGroup M] [Module F M]
  [Fintype J] [DecidableEq J] {Y : J → Type} [∀ i, Fintype (Y i)]
  {a b o : ∀ i, Y i} {u : ∀ i, Y i → M} {rank : ∀ i, Y i → ℕ}
  {r p e : ℕ} {A : Mat F r p} {w : Fin p → ℤ} {D : Prices r e}
  {B : Selection p} {S : Selection r}
  {owner : Fin p → J} {L : ∀ i, Y i → Selection p} {raw : J → Selection p → M}
  {T : Selection r → (J → M) → F}

theorem extend {f : (J → M) → F} (nz : f (evaluate u a) ≠ 0) (rank : ∀ i, Y i → ℕ) :
    ∃ b, Weak rank a b ∧ Maximal f u rank b := by
  classical
  let s := univ.filter (fun b => Weak rank a b ∧ f (evaluate u b) ≠ 0)
  let wt := fun (b : ∀ i, Y i) => ∑ i, rank i (b i)
  have h : a ∈ s := mem_filter.mpr ⟨mem_univ _,.refl,nz⟩
  obtain ⟨b,r,top⟩ := exists_max_image s wt ⟨_,h⟩
  obtain ⟨rise,u⟩ := (mem_filter.mp r).2
  refine ⟨b,rise,u,?_⟩
  intro c step k
  have t := top c (mem_filter.mpr ⟨mem_univ _,rise.trans step,k⟩)
  funext i
  rcases step i with eq|gt
  · exact eq
  apply False.elim
  exact not_lt.mpr t (sum_lt_sum (fun j _ => by
    rcases step j with e|e
    · exact le_of_eq (congrArg _ e.symm)
    exact le_of_lt e) ⟨i,mem_univ _,gt⟩)

def First (rank : ∀ i, Y i → ℕ) (o : ∀ i,Y i) :=
  ∀ i y, o i ≠ y → rank i (o i) < rank i y

theorem First.keep (first : First rank o) (h : Weak rank a b) (i)
    (v : o i ≠ a i) : o i ≠ b i := by
  rcases h i with e|e
  · rwa [e]
  intro t
  exact lt_irrefl _ (lt_of_lt_of_eq ((first i _ v).trans e) (congrArg _ t.symm))

theorem blank (d : Dictionary F owner raw u L rank)
    (f : Evaluation owner raw T A w D B S) (v : Completed A B S)
    (no : NoNeutral A w D B S) (first : First rank o)
    (base : ∀ i, u i (o i) = raw i ∅) (real : ∀ i y, L i y = ∅ → y = o i) :
    Maximal (T S) u rank o := by
  constructor
  · have h := (f.ties S B).mpr (Tight.refl v)
    have e : evaluate u o = response owner raw (B ∆ B) := by
      funext i
      rw [evaluate,base,response,symmDiff_self]
      simp [piece]
    rwa [e]
  intro b _ nz
  obtain ⟨c,l,m⟩ := extend nz rank
  have tie := (maximal_cut m d f).tie
  have z : join owner L c = ∅ := by
    rw [← delta B,no _ tie,symmDiff_self]
    rfl
  funext i
  by_contra e
  apply first.keep l i (Ne.symm e)
  exact (real i _ (by rw [← d.split c i,z]; simp [piece])).symm

end NR15.Root.Slots
