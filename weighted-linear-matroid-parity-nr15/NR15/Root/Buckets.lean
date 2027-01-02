import NR15.Root.Wages

/-! Heavy-path decomposition with sparse bilateral adjacency. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS.Spine
open NR53 NR15.Run Finset RangeCheck Chain
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {L : I → H} {e : I → ℕ} {χ : I → Bool}
  {a n b : ℕ} {i j : I} {S T : Finset I}
  {U : Bool → Finset ℕ} {k : Bool → ℕ} {r : Bool → Index}
  {d : Many.Sides Bank} {x : Surface F} {δ : I → Finset I}
  {h : I → I} {o : Mem ℕ}


def kids (h : I → I) (i : I) := univ.filter (fun j => h j = i)
def stars (h : I → I) (i : I) := insert (h i) (kids h i)

theorem stars_links (p : ∀ i, h (h i) = h i) : Links h (stars h) := by
  constructor
  · intro i j m
    simp [stars,kids] at m
    rcases m with rfl|rfl <;> simp [p]
  intro S v i m j q
  have y := v i m (mem_insert_self ..)
  exact v (h i) y (mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,q⟩))

theorem stars_symm (h : I → I) : Layers.Symmetric (stars h) := by
  intro i j m
  simp [stars,kids] at *
  grind

def offer (z : Mem Stack) (a b : ℕ) := store z a (Stack.push (z a) b)
def buckets (l : Stack) (o : Mem ℕ) (n : ℕ) :=
  NR53.scan (fun _ => Stack.zero) (fun j z => offer z (o (l.2 j)) (l.2 j)) n
def arrows (l : Stack) (o : Mem ℕ) :=
  Stack.spread l (fun _ => Stack.zero) fun j => Stack.push (buckets l o l.1 j) (o j)
variable {l : Stack}

theorem buckets_lists (g : Stack.Lists l (names e)) (b : n ≤ l.1) (i : ℕ) :
    Stack.Lists (buckets l o n i)
      ((support (l.front n)).filter fun j => o j = i) := by
  induction n with
  | zero => simp [Stack.Lists,buckets,support,Stack.front,Stack.zero,NR53.scan]
  | succ n ih =>
    have a := ih (by omega)
    rw [Stack.front_succ,filter_insert]
    change Stack.Lists (offer (buckets l o n) (o (l.2 n)) (l.2 n) i) _
    by_cases y : o (l.2 n) = i
    · rw [offer,y,store_same,ite_eq_left rfl]
      constructor
      · have v : Stack.Names id (buckets l o n i)
            ((support (l.front n)).filter fun j => o j = i) := by
          simpa [Stack.Names,support] using a.1
        simpa [Stack.Names,support] using v.push (l.2 n)
      rw [card_insert_of_notMem (fun w => g.fresh b (mem_filter.mp w).1)]
      exact congrArg Nat.succ a.2
    rw [offer,store_other _ _ (Ne.symm y),ite_eq_right y]
    exact a

theorem bucket (g : Stack.Lists l (names e)) (p : Function.Injective e)
    (w : ∀ i, o (e i) = e (h i)) (i : I) :
    Stack.Lists (buckets l o l.1 (e i)) ((kids h i).image e) := by
  have a := buckets_lists (o:=o) g le_rfl (e i)
  rw [show support (l.front l.1) = names e from g.1] at a
  have y : ((names e).filter fun j => o j = e i) = (kids h i).image e := by
    ext j
    constructor
    · intro m
      obtain ⟨z,b⟩ := mem_filter.mp m
      obtain ⟨u,t,rfl⟩ := mem_image.mp z
      exact mem_image_of_mem _ (mem_filter.mpr ⟨t,p ((w u).symm.trans b)⟩)
    intro m
    obtain ⟨u,t,rfl⟩ := mem_image.mp m
    exact mem_filter.mpr ⟨named _ _,(w u).trans (congrArg e (mem_filter.mp t).2)⟩
  rwa [y] at a

theorem arrows_ok (g : Stack.Lists l (names e)) (p : Function.Injective e)
    (w : ∀ i, o (e i) = e (h i)) (i : I) :
    Stack.Names e (arrows l o (e i)) (stars h i) ∧
      (arrows l o (e i)).1 = (kids h i).card+1 := by
  have a := bucket g p w i
  have m : e i ∈ support l := g.1.symm ▸ named _ _
  rw [arrows,Stack.spread_on m,w]
  exact ⟨Stack.Names.push a.1 (h i),congrArg Nat.succ
    (a.2.trans (card_image_of_injective _ p))⟩

theorem arrows_sparse (g : Stack.Lists l (names e)) (p : Function.Injective e)
    (w : ∀ i, o (e i) = e (h i)) (a : ∀ i, h (h i) = h i)
    (v : AllOrNone h T) : ∑ i ∈ T, (arrows l o (e i)).1 ≤ 2*T.card := by
  have y : univ.filter (fun j => h j ∈ T) = T := by
    ext j
    rw [mem_filter,and_iff_right (mem_univ _)]
    exact ⟨fun m => v _ m j (a j).symm,fun m => v _ m _ (a j)⟩
  simp only [fun i => (arrows_ok g p w i).2,kids,sum_add_distrib,
    sum_card_fiberwise_eq_card_filter,y,sum_const,nsmul_eq_mul,mul_one,two_mul]
  simp

end NR15.Root.DNS.Spine

