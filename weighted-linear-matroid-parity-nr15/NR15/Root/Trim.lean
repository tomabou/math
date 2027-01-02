import NR15.Root.SparseRun

/-! The low-degree subset is obtained in one current-axis scan. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS.Chain
open NR53 NR15.Run Finset RangeCheck Many
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {L : I → H} {e : I → ℕ} {χ : I → Bool}
  {a n b : ℕ} {i j : I} {S : Finset I}
  {U : Bool → Finset ℕ} {k : Bool → ℕ} {r : Bool → Index}
  {d : Sides Bank}

  {x : Surface F} {δ : I → Finset I}

theorem take_lists {s : Stack} {V : Finset ℕ} (p : Stack.Lists s V) (m : Mem Bool) :
    Stack.Lists (Stack.takeIf m s s.1) (V.filter fun i => m i = true) := by
  have d (n : ℕ) (h : n ≤ s.1) :
      (Stack.takeIf m s n).1 =
        ((support (s.front n)).filter fun i => m i = true).card := by
    induction n with
    | zero => simp [Stack.takeIf,NR53.scan,Stack.zero,support,Stack.front]
    | succ n ih =>
      rw [show Stack.takeIf m s (n+1) =
        (if m (s.2 n) then Stack.push (Stack.takeIf m s n) (s.2 n) else Stack.takeIf m s n)
          from rfl,Stack.front_succ,filter_insert]
      split
      · rw [card_insert_of_notMem (fun t => p.fresh (by omega : n < s.1) (mem_filter.mp t).1)]
        exact congrArg Nat.succ (ih (by omega))
      exact ih (by omega)
  rw [← p.1]
  exact ⟨Stack.contents ..,d _ le_rfl⟩

theorem pop_lists {s : Stack} {V : Finset ℕ} (p : Stack.Lists s V) (h : 0 < s.1) :
    Stack.Lists s.pop (V.erase s.top) := by
  have b := p.prefix (Nat.sub_le s.1 1)
  have j := Stack.front_succ s (s.1-1)
  rw [Nat.sub_add_cancel h,show support (s.front s.1) = V from p.1] at j
  rw [j,Stack.top,erase_insert (p.fresh (by omega : s.1-1 < s.1))]
  exact b

def chooseLow (x : Surface F) (a j : ℕ) := decide (degree x j ≤ 3*a)
def collectLow (x : Surface F) (a : ℕ) :=
  Stack.takeIf (chooseLow x a) (listAll x) (listAll x).1
def low (x : Surface F) (a : ℕ) :=
  let s := collectLow x a
  if s.1 = (listAll x).1 then s.pop else s

def small (K : Matrix I I F) (χ : I → Bool) (x : Surface F) (a : ℕ) : Finset I :=
  univ.filter fun i => deg K (weight x χ) i ≤ 3*a

theorem Prepared.low (p : Prepared K L e χ U k x δ) (a : ℕ) :
    Stack.Lists (collectLow x a) ((small K χ x a).image e) := by
  have h : ((small K χ x a).image e) =
      (names e).filter fun j => chooseLow x a j = true := by
    ext j
    constructor
    · intro v
      obtain ⟨i,u,rfl⟩ := mem_image.mp v
      exact mem_filter.mpr ⟨named _ _,by simpa [chooseLow,p.degree] using (mem_filter.mp u).2⟩
    intro v
    obtain ⟨w,t⟩ := mem_filter.mp v
    obtain ⟨i,u,rfl⟩ := mem_image.mp w
    exact mem_image_of_mem e (mem_filter.mpr ⟨u,by simpa [chooseLow,p.degree] using t⟩)
  rw [h]
  exact take_lists p.all _

theorem proper_other (s : ∀ i j, K i j = -K j i) (h : Proper L K S) :
    Proper L K Sᶜ := by
  obtain ⟨u,b,p,c,d,t⟩ := h
  refine ⟨?_,?_,?_,d,fun j => -c j,?_⟩
  · exact nonempty_iff_ne_empty.mpr (by simpa)
  · intro y
    obtain ⟨i,m⟩ := u
    exact mem_compl.mp (show i ∈ Sᶜ from y.symm ▸ mem_univ i) m
  · exact fun i m j e => mem_compl.mpr fun v => mem_compl.mp m (p _ v _ e.symm)
  intro i m j y
  rw [compl_compl] at y
  rw [s,t _ y _ m,neg_mul,mul_comm]

theorem Prepared.trim [Nonempty I] (p : Prepared K L e χ U k x δ) (a : ℕ)
    (s : ∀ i j, K i j = -K j i) :
    ∃ A ⊆ small K χ x a, A ≠ univ ∧ Stack.Lists (Chain.low x a) (A.image e) ∧
      ((∀ S ⊆ A, ¬Proper L K S) → ∀ S ⊆ small K χ x a, ¬Proper L K S) := by
  let V := small K χ x a
  let z := collectLow x a
  have h := p.low a
  have c : z.1 = V.card := h.2.trans (card_image_of_injective _ p.inj)
  by_cases w : z.1 = (listAll x).1
  · have v : V = univ := eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ,← c,w,p.size_eq])
    have t : 0 < z.1 := by rw [w,p.size_eq]; exact Fintype.card_pos
    have q : z.top ∈ V.image e := h.get (by change z.1-1 < z.1; omega)
    obtain ⟨i,y,m⟩ := mem_image.mp q
    refine ⟨V.erase i,erase_subset _ _,?_,?_,?_⟩
    · exact fun b => notMem_erase i V (b.symm ▸ mem_univ _)
    · rw [Chain.low,ite_eq_left w,image_erase p.inj,m]
      exact pop_lists h t
    intro g S u d
    by_cases r : i ∈ S
    · exact g Sᶜ (fun j h₁ => mem_erase.mpr
        ⟨fun q => mem_compl.mp h₁ (q.symm ▸ r),v.symm ▸ mem_univ _⟩) (proper_other s d)
    exact g S (fun j h₁ => mem_erase.mpr ⟨fun q => r (q ▸ h₁),u h₁⟩) d
  refine ⟨V,Subset.refl _,?_,?_,fun h => h⟩
  · intro b
    exact w (by rw [c,b,card_univ,p.size_eq])
  rw [Chain.low,ite_eq_right w]
  exact h

end NR15.Root.DNS.Chain
