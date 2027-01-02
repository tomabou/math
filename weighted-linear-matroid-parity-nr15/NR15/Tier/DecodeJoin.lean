import NR15.Tier.StudyQuestion
/-! Unpack a sparse group of selected arms by concatenating the
disjoint physical supports in the terminal ledger. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Study.Decode
open NR53 Finset NR15.Root.DNS NR15.Root.DNS.RangeCheck NR15.Run
open NR15.Root.Flag (Sequence)
open scoped Classical
variable {F I : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {p h n m k : ℕ} {J : Selection p} {K : Selection (p+h)}
  {M : Mem Stack} {a : Stack} {e : I → ℕ} {o : I → I}
  {d : I → Selection m} {X : Finset I} {w : Sequence I F} {y : OA.Output}
  {t : ℝ}

def collect (M : Mem Stack) (a : Stack) (n : ℕ) :=
  NR53.scan Stack.zero (fun j b => Stack.cat b (M (a.2 j))) n
def flatten (M : Mem Stack) (a : Stack) := collect M a a.1

theorem collect_len (M : Mem Stack) (a : Stack) (k : ℕ) :
    (collect M a k).1 = ∑ j ∈ range k, (M (a.2 j)).1 := by
  induction k with
  | zero => simp [collect,NR53.scan,Stack.zero]
  | succ k ih =>
    rw [show collect M a (k+1) = Stack.cat (collect M a k) (M (a.2 k)) from rfl,
      Stack.cat_len,ih,sum_range_succ]

theorem collect_mem (M : Mem Stack) (a : Stack) (k j : ℕ) :
    j ∈ support (collect M a k) ↔ ∃ i < k, j ∈ support (M (a.2 i)) := by
  induction k with
  | zero => simp [collect,NR53.scan,Stack.zero,support]
  | succ k ih =>
    rw [show collect M a (k+1) = Stack.cat (collect M a k) (M (a.2 k)) from rfl,
      support,Stack.cat,Stack.put_range,mem_union,← support,ih]
    constructor
    · rintro (⟨i,q,m⟩|m)
      · exact ⟨i,by omega,m⟩
      exact ⟨k,by omega,m⟩
    rintro ⟨i,q,m⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp q with u|rfl
    · exact .inl ⟨i,u,m⟩
    exact .inr m

theorem flatten_lists (g : Function.Injective e) (z : Stack.Lists a (X.image e))
    (d₀ : ∀ i, Stack.Lists (M (e i)) ((d i).image Fin.val))
    (u : Set.PairwiseDisjoint (X : Set I) d) :
    Stack.Lists (flatten M a) ((X.biUnion d).image Fin.val) := by
  constructor
  · ext j
    rw [flatten,collect_mem]
    constructor
    · rintro ⟨i,q,v⟩
      obtain ⟨l,m,k⟩ := mem_image.mp (z.get q)
      rw [← k,(d₀ l).1] at v
      obtain ⟨r,f,rfl⟩ := mem_image.mp v
      exact mem_image_of_mem _ (mem_biUnion.mpr ⟨l,m,f⟩)
    rintro v
    obtain ⟨r,t,rfl⟩ := mem_image.mp v
    obtain ⟨l,s,f⟩ := mem_biUnion.mp t
    obtain ⟨i,q,y⟩ := z.exists (mem_image_of_mem e s)
    exact ⟨i,q,by rw [y,(d₀ l).1]; exact mem_image_of_mem _ f⟩
  rw [flatten,collect_len,z.sum (fun i => (M i).1),sum_image g.injOn,
    card_image_of_injective _ Fin.val_injective,card_biUnion u]
  exact sum_congr rfl fun i _ => (d₀ i).2.trans (card_image_of_injective _ Fin.val_injective)

theorem flatten_arms (g : Function.Injective e) (z : Stack.Lists a (OA.arms e o X))
    (d₀ : ∀ i, Stack.Lists (M (e i)) ((d i).image Fin.val))
    (u : Set.PairwiseDisjoint (X : Set I) d) (v : ∀ i, d (o i) = ∅) :
    Stack.Lists (flatten M a) ((X.biUnion d).image Fin.val) := by
  have s : NR15.Root.Flag.Wires.touched o X ⊆ X := filter_subset _ _
  have q : (NR15.Root.Flag.Wires.touched o X).biUnion d = X.biUnion d := by
    ext j
    rw [mem_biUnion,mem_biUnion]
    refine ⟨fun ⟨i,m,k⟩ => ⟨i,s m,k⟩,?_⟩
    rintro ⟨i,m,k⟩
    refine ⟨i,mem_filter.mpr ⟨m,?_⟩,k⟩
    intro e
    rw [← e,v] at k
    exact notMem_empty _ k
  rw [← q]
  exact flatten_lists g z d₀ (fun _ a _ b n => u (s a) (s b) n)

end NR15.Tier.Study.Decode
