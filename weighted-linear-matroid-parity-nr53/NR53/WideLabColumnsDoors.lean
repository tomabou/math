import NR53.WideLabAlignCore
import NR53.WideLabTrialSignals

/-! The insertion index of a hidden component is the first old column whose mask contains its distinguished coordinate. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Ledger.Columns
open Matrix Finset Module Skew Upper.Align
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n m : ℕ} {V : Type} [Fintype V] [DecidableEq V]
  {Γ : V → Spin.Structure (Fin m)}
  {c d : Upper (Fin m)} {a b : Spin.Structure (Fin m)}
  {j : V → Fin m} {door key : V → ℕ} {time : V → ℤ}
  {o k r : ℕ} {g : V} {l : ℤ}
  {κ : Archive F (Fin m)}
  {S R : Finset V}
  {ls rs : List (ℤ × Spin.Structure (Fin m))}
  {code : ℤ × Spin.Structure (Fin m) → ℕ}

def First (κ : Archive F (Fin m)) (j : V → Fin m) (door : V → ℕ) :=
  ∀ g, door g ≤ κ.count ∧ (door g < κ.count → κ.zone (door g) (j g)) ∧
    ∀ i, i < κ.count → κ.zone i (j g) → door g ≤ i

def Carries (κ : Archive F (Fin m)) (o : ℕ) (c : Upper (Fin m)) :=
  ∃ r ρ π p s P A, Upper.Kept κ.Known r o c ρ π p s P A

theorem Carries.span (u : Carries κ o c) : κ.Span o (o+c.nodes) c.zone := by
  obtain ⟨_,_,_,_,_,_,_,e⟩ := u
  exact e.taped.span

theorem Carries.pieces (u : Carries κ o (.merge c d)) :
    Carries κ o c ∧ Carries κ (o+c.nodes) d ∧ Disjoint c.zone d.zone := by
  obtain ⟨_,_,_,_,_,_,_,e⟩ := u
  obtain ⟨_,_,_,_,a,b,m,_⟩ := parts e
  exact ⟨⟨_,_,_,_,_,_,_,a⟩,⟨_,_,_,_,_,_,_,b⟩,m⟩

theorem Carries.down (u : Carries κ o (.rise l c)) :
    Carries κ o c ∧ o+c.nodes < κ.count ∧ ∀ i, κ.zone (o+c.nodes) i ↔ i ∈ c.zone := by
  obtain ⟨_,_,_,_,_,_,_,e⟩ := u
  generalize h : Upper.rise l c = z at e
  induction e with
  | raise v _ _ _ _ _ _ _ _ _ k =>
    cases h
    exact ⟨⟨_,_,_,_,_,_,_,v⟩,k.valid,k.area⟩
  | adjust _ _ _ ih => exact ih h
  | _ => cases h

def size (Γ : V → Spin.Structure (Fin m)) (g : V) := (Γ g).nodes+1
def start (Γ : V → Spin.Structure (Fin m)) (door : V → ℕ) (o : ℕ) :=
  o + ∑ g with door g < o, size Γ g
def post (Γ : V → Spin.Structure (Fin m)) (door : V → ℕ) (o : ℕ) :=
  start Γ door o + ∑ g with door g = o, size Γ g
def inset (Γ : V → Spin.Structure (Fin m)) (door key : V → ℕ) (g : V) :=
  start Γ door (door g) + ∑ h with door h = door g ∧ key h < key g, size Γ h

theorem start_zero : start Γ door 0 = 0 := by simp [start]

theorem start_one (Γ : V → Spin.Structure (Fin m)) (door : V → ℕ) (o : ℕ) :
    start Γ door (o+1) = post Γ door o + 1 := by
  have h : (univ.filter fun g => door g < o+1) =
      (univ.filter fun g => door g < o) ∪ (univ.filter fun g => door g = o) := by
    ext
    simp only [mem_union,mem_filter,mem_univ,true_and]
    omega
  unfold post start
  rw [h,sum_union (disjoint_filter.mpr (by intro i _;omega))]
  omega

/-! A pre-order lower bound on first contact is propagated to both children by disjointness. -/
section

structure Window (κ : Archive F (Fin m)) (j : V → Fin m) (door : V → ℕ)
    (o : ℕ) (c : Upper (Fin m)) : Prop where
  read : Carries κ o c
  bound : o+c.nodes ≤ κ.count
  lower : ∀ g, j g ∈ c.zone → o ≤ door g
  only : ∀ g, j g ∈ c.zone → j g ∈ c.hidden

variable (f : First κ j door)
include f

theorem Window.hit (w : Window κ j door o c) (x : o ≤ door g) (y : door g < o+c.nodes) :
    j g ∈ c.zone :=
  w.read.span.inside _ x y _ ((f g).2.1 (y.trans_le w.bound))

theorem Window.pieces (w : Window κ j door o (.merge c d)) :
    Window κ j door o c ∧ Window κ j door (o+c.nodes) d ∧ Disjoint c.zone d.zone := by
  obtain ⟨h,k,y⟩ := w.read.pieces
  have b : o+c.nodes+d.nodes ≤ κ.count := by rw [add_assoc];exact w.bound
  have a : Window κ j door o c :=
    ⟨h,by omega,fun g x => w.lower g (.inl x),fun g x =>
      Or.resolve_right (w.only g (.inl x)) (fun q => Set.disjoint_left.mp y x (d.hidden_subset q))⟩
  refine ⟨a,⟨k,b,?_,fun g x =>
      Or.resolve_left (w.only g (.inr x)) (fun q => Set.disjoint_left.mp y (c.hidden_subset q) x)⟩,y⟩
  intro g x
  by_contra! q
  exact Set.disjoint_left.mp y (a.hit f (w.lower g (.inr x)) q) x

theorem Window.below (w : Window κ j door o (.rise l c)) :
    Window κ j door o c ∧
    (∀ g, door g = o+c.nodes → j g ∈ c.zone) ∧
    (∀ g, j g ∈ c.zone → door g ≤ o+c.nodes) := by
  obtain ⟨v,y,m⟩ := w.read.down
  refine ⟨⟨v,y.le,w.lower,w.only⟩,?_,fun g x => (f g).2.2 _ y ((m _).mpr x)⟩
  intro g x
  apply w.hit f (by omega)
  rw [x,Upper.nodes]
  omega

theorem Window.real (w : Window κ j door o (.real a)) (h : k < a.nodes) :
    post Γ door (o+k) = start Γ door o + k := by
  have t (g) (b : door g < o+k+1) : door g < o := by
    by_contra! x
    have z : door g < o+(Upper.real a).nodes := by change door g < o+a.nodes;omega
    exact w.only g (w.hit f x z)
  have l : (univ.filter fun g => door g < o+k+1) = univ.filter fun g => door g < o := by
    ext
    simp only [mem_filter,mem_univ,true_and]
    exact ⟨t _,by omega⟩
  have s := start_one Γ door (o+k)
  unfold start at s ⊢
  rw [l] at s
  omega

end

/-! The names of all hidden sites, with no dependence on the order of application of the lower operators. -/
structure Directory (Γ : V → Spin.Structure (Fin m)) (j : V → Fin m)
    (key : V → ℕ) : Prop where
  axis : ∀ g, j g ∈ (Γ g).zone
  eq : ∀ g h, j g ∈ (Γ h).zone → g = h
  inj : Function.Injective key

def Sites (Γ : V → Spin.Structure (Fin m)) (key : V → ℕ) (time : V → ℤ)
    (code : ℤ × Spin.Structure (Fin m) → ℕ) (c : Upper (Fin m)) :=
  ∀ l a, c.Site l a → ∃ g, a.zone = (Γ g).zone ∧ time g = l ∧ key g = code (l,a)

theorem Sites.left (h : Sites Γ key time code (.merge c d)) : Sites Γ key time code c :=
  fun l a b => h l a (.inl b)

theorem Sites.right (h : Sites Γ key time code (.merge c d)) : Sites Γ key time code d :=
  fun l a b => h l a (.inr b)

theorem Directory.live {top : ℕ → ℕ} {bottom : V → ℕ}
    (h : Directory Γ j key) (u : Sequence Γ top bottom time o k c a S)
    (g : V) (v : g ∈ S) : j g ∈ c.zone := by
  induction u with
  | real => exact False.elim (notMem_empty _ v)
  | cut e =>
    obtain rfl := mem_singleton.mp v
    simp only [Upper.zone,Upper.full,Structure.zone,e,h.axis]
  | merge _ _ _ x y => exact Or.imp x y (mem_union.mp v)
  | rise _ _ x => exact x v

def Written (Γ : V → Spin.Structure (Fin m)) (j : V → Fin m)
    (door key : V → ℕ) (time : V → ℤ) (o : ℕ) (c : Upper (Fin m)) :=
  ∃ a S, Sequence Γ (post Γ door) (inset Γ door key) time o (start Γ door o) c a S ∧
    start Γ door o + a.nodes = start Γ door (o+c.nodes) ∧
    ∀ g, j g ∈ c.zone → door g < o+c.nodes

theorem Written.join (h : Directory Γ j key) (u : Written Γ j door key time o c)
    (v : Written Γ j door key time (o+c.nodes) d) (a : Disjoint c.zone d.zone) :
    Written Γ j door key time o (.merge c d) := by
  obtain ⟨α,S,w,y,s⟩ := u
  obtain ⟨β,T,x,z,t⟩ := v
  rw [← y] at x
  refine ⟨_,_,w.merge x (Finset.disjoint_left.mpr (fun {g} p q =>
    Set.disjoint_left.mp a (h.live w g p) (h.live x g q))),?_,?_⟩
  · rw [Upper.nodes,Structure.nodes,← add_assoc,y,← add_assoc,z]
  intro g r
  rw [Upper.nodes,← add_assoc]
  exact Or.elim r (fun p => (s _ p).trans_le (Nat.le_add_right _ _)) (t g)

/-! The insertion coordinate of a leaf counts the full sizes of exactly the preceding leaves in the same footer. -/
theorem footer_count (c : Upper (Fin m)) (ls : List (ℤ × Spin.Structure (Fin m))) :
    (footer c ls).nodes = c.nodes := by
  induction ls generalizing c with
  | nil => rfl
  | cons a ls h => exact h (.merge c (.cut a.1 a.2))

def SoFar (Γ : V → Spin.Structure (Fin m)) (j : V → Fin m)
    (door key : V → ℕ) (time : V → ℤ) (code : ℤ × Spin.Structure (Fin m) → ℕ)
    (o k : ℕ) (c : Upper (Fin m)) (ls : List (ℤ × Spin.Structure (Fin m))) :=
  ∃ a S T, Sequence Γ (post Γ door) (inset Γ door key) time o (start Γ door o) c a S ∧
    start Γ door o + a.nodes = start Γ door k + ∑ g ∈ T, size Γ g ∧
    (∀ g, g ∈ T ↔ door g = k ∧ j g ∈ c.zone) ∧
    ∀ g ∈ T, ∃ t ∈ ls, key g = code t

theorem SoFar.begin (u : Written Γ j door key time o c) :
    SoFar Γ j door key time code o (o+c.nodes) c [] := by
  obtain ⟨a,S,t,e,h⟩ := u
  refine ⟨_,_,∅,t,by simp [e],?_,fun g x => False.elim (notMem_empty _ x)⟩
  intro g
  simp only [notMem_empty,false_iff]
  exact fun a => (h g a.2).ne a.1

theorem front (h : Directory Γ j key) (y : ∀ i, i ∈ S ↔ door i = k ∧ j i ∈ c.zone)
    (e : j g ∉ c.zone) (u : door g = k)
    (small : ∀ p ∈ S, key p ≤ key g)
    (large : ∀ i, door i = k → j i ∉ c.zone → key g ≤ key i) :
    inset Γ door key g = start Γ door k + ∑ p ∈ S, size Γ p := by
  unfold inset
  rw [u]
  congr 2
  ext p
  simp only [mem_filter,mem_univ,true_and,y]
  constructor
  · rintro ⟨a,b⟩
    exact ⟨a,by_contradiction (fun z => b.not_ge (large p a z))⟩
  rintro ⟨a,b⟩
  exact ⟨a,lt_of_le_of_ne (small _ ((y _).mpr ⟨a,b⟩)) (fun w => e (h.inj w ▸ b))⟩

/-! Insertion of the last ordered root accounts for its entire lower block and one distinguished cut column. -/
theorem SoFar.step (h : Directory Γ j key)
    (v : SoFar Γ j door key time code o k c ls)
    (id : b.zone = (Γ g).zone) (date : time g = l)
    (name : key g = code (l,b)) (t : door g = k) (d : Disjoint c.zone b.zone)
    (small : ∀ i ∈ ls, code i ≤ code (l,b))
    (large : ∀ p, door p = k → j p ∉ c.zone → key g ≤ key p) :
    SoFar Γ j door key time code o k (.merge c (.cut l b)) (ls++[(l,b)]) := by
  obtain ⟨a,S,T,e,n,y,x⟩ := v
  have out : j g ∉ c.zone :=
    fun r => Set.disjoint_left.mp d r (by rw [id];exact h.axis _)
  have low : ∀ p ∈ T, key p ≤ key g := by
    intro p b₀
    obtain ⟨i,r,q⟩ := x p b₀
    rw [q,name]
    exact small _ r
  have z := front h y out t low large
  rw [← n] at z
  have u : g ∉ T := fun r => out ((y _).mp r).2
  refine ⟨_,_,insert g T,e.merge (.cut id z date) (Finset.disjoint_singleton_right.mpr
      (fun p => out (h.live e _ p))),?_,?_,?_⟩
  · rw [Structure.nodes,Structure.nodes,sum_insert u,← add_assoc,n]
    unfold size
    omega
  · intro i
    rw [mem_insert,y]
    change (i = g ∨ _) ↔ _ ∧ (j i ∈ c.zone ∨ j i ∈ b.zone)
    rw [id]
    constructor
    · rintro (rfl|⟨q,f⟩)
      · exact ⟨t,.inr (h.axis _)⟩
      exact ⟨q,.inl f⟩
    rintro ⟨q,r|r⟩
    · exact .inr ⟨q,r⟩
    exact .inl (h.eq _ _ r)
  intro i r
  rcases mem_insert.mp r with rfl|w
  · exact ⟨_,List.mem_append_right _ (List.mem_singleton_self _),name⟩
  obtain ⟨m,o,p⟩ := x i w
  exact ⟨m,List.mem_append_left _ o,p⟩

/-! The prefix proof uses only upper masks, so a long series of records with the same row set does not need extra cuts. -/
theorem write_list (h : Directory Γ j key) (f : First κ j door)
    (s : ls.Pairwise (fun x y => code x ≤ code y))
    (w : Window κ j door o (footer c ls))
    (v : Sites Γ key time code (footer c ls))
    (low : ∀ g, j g ∈ (footer c ls).zone → door g ≤ o+c.nodes)
    (high : ∀ g, door g = o+c.nodes → j g ∉ (footer c ls).zone →
      ∀ i ∈ ls, code i ≤ key g)
    (base : Window κ j door o c → Sites Γ key time code c → Written Γ j door key time o c) :
    SoFar Γ j door key time code o (o+c.nodes) (footer c ls) ls := by
  induction ls using List.reverseRecOn with
  | nil => exact SoFar.begin (base w v)
  | append_singleton ls x ih =>
    obtain ⟨l,b⟩ := x
    rw [by_append] at w v low high ⊢
    change Window κ j door o (.merge (footer c ls) (.cut l b)) at w
    change Sites Γ key time code (.merge (footer c ls) (.cut l b)) at v
    obtain ⟨w₀,w₁,d⟩ := w.pieces f
    obtain ⟨g,a,t,k⟩ := v.right l b ⟨rfl,rfl⟩
    have m : j g ∈ b.zone := a.symm ▸ h.axis _
    have y : door g = o+c.nodes := by
      have i := w₁.lower _ m
      rw [footer_count] at i
      exact le_antisymm (low g (.inr m)) i
    obtain ⟨r,_,z⟩ := List.pairwise_append.mp s
    have last (i) (p : i ∈ ls) : code i ≤ code (l,b) := z i p _ (List.mem_singleton_self _)
    have strong : ∀ p, door p = o+c.nodes → j p ∉ (footer c ls).zone → key g ≤ key p := by
      intro p e u
      by_cases q : j p ∈ b.zone
      · rw [a] at q
        rw [h.eq _ _ q]
      rw [k]
      exact high p e (fun y => Or.elim y u q) _ (by simp)
    have lower : ∀ p, door p = o+c.nodes → j p ∉ (footer c ls).zone →
        ∀ i ∈ ls, code i ≤ key p := by
      intro p e u i b
      exact (last i b).trans (k ▸ strong p e u)
    exact (ih r w₀ v.left (fun g q => low g (.inl q)) lower).step h a t k y d last strong

/-! At a completed footer every cut at the current insertion point has been issued. The next upper record then advances the output position by one. -/
theorem write_end (h : Directory Γ j key) (f : First κ j door)
    (s : ls.Pairwise (fun x y => code x ≤ code y))
    (w : Window κ j door o (footer c ls))
    (v : Sites Γ key time code (footer c ls))
    (low : ∀ g, j g ∈ (footer c ls).zone → door g ≤ o+(footer c ls).nodes)
    (high : ∀ g, door g = o+(footer c ls).nodes → j g ∈ (footer c ls).zone)
    (base : Window κ j door o c → Sites Γ key time code c → Written Γ j door key time o c) :
    ∃ a S, Sequence Γ (post Γ door) (inset Γ door key) time o (start Γ door o)
      (footer c ls) a S ∧ post Γ door (o+(footer c ls).nodes) = start Γ door o + a.nodes := by
  rw [footer_count] at low high ⊢
  obtain ⟨a,S,T,e,y,r,_⟩ :=
    write_list h f s w v low (fun g z d => False.elim (d (high g z))) base
  have a₀ : T = univ.filter (fun g => door g = o+c.nodes) := by
    ext g
    simp only [mem_filter,mem_univ,true_and,r]
    exact and_iff_left_of_imp (high g)
  rw [a₀] at y
  exact ⟨_,_,e,y.symm⟩

theorem write_core (h : Directory Γ j key) (f : First κ j door) (s : Core code c)
    (w : Window κ j door o c) (v : Sites Γ key time code c) :
    Written Γ j door key time o c := by
  induction s generalizing o with
  | real a =>
    refine ⟨a,∅,.real (fun i r => w.real f r),?_,
      fun g r => False.elim (w.only g r)⟩
    have e : (univ.filter fun g => door g < o+a.nodes) = univ.filter fun g => door g < o := by
      ext g
      simp only [mem_filter,mem_univ,true_and]
      exact ⟨fun b => by_contradiction
        (fun x => w.only g (w.hit f (le_of_not_gt x) b)),by omega⟩
    unfold start
    rw [Upper.nodes,e]
    omega
  | join _ _ a b =>
    obtain ⟨w₀,w₁,t⟩ := w.pieces f
    exact (a w₀ v.left).join h (b w₁ v.right) t
  | @lift c l ls _ s ih =>
    obtain ⟨p,q,r⟩ := w.below f
    obtain ⟨a,S,t,e⟩ := write_end h f s p v r q (fun a b => ih a b)
    refine ⟨_,_,t.rise e,?_,?_⟩
    · rw [Structure.nodes,Upper.nodes,← add_assoc,← add_assoc,start_one,e]
    intro g z
    rw [Upper.nodes,← add_assoc]
    exact Nat.lt_succ_of_le (r g z)

theorem write_all (h : Directory Γ j key) (f : First κ j door) (s : Sorted code c)
    (w : Carries κ 0 c) (v : Sites Γ key time code c)
    (count : κ.count = c.nodes) (covered : ∀ g, j g ∈ c.hidden) :
    ∃ a S, Sequence Γ (post Γ door) (inset Γ door key) time 0 0 c a S ∧
      post Γ door c.nodes = a.nodes := by
  obtain ⟨c,ls,rfl,x,y⟩ := s
  have z : Window κ j door 0 (footer c ls) :=
    ⟨w,by rw [zero_add,count],fun _ _ => Nat.zero_le _,fun g _ => covered g⟩
  have k := write_end h f y z v (fun i _ => by rw [zero_add,← count];exact (f i).1)
      (fun i _ => (footer c ls).hidden_subset (covered i)) (write_core h f x)
  simpa only [start_zero,zero_add] using k

/-! The sorting key uses the physical lower root number. The proof-only inverse is applied exclusively to sites with that zone. -/
def lookup (Γ : V → Spin.Structure (Fin m)) (key : V → ℕ)
    (x : ℤ × Spin.Structure (Fin m)) :=
  if h : ∃ g, x.2.zone = (Γ g).zone then key h.choose else 0

theorem Directory.lookup_eq (h : Directory Γ j key) (e : a.zone = (Γ g).zone) :
    lookup Γ key (l,a) = key g := by
  let p : ∃ i, a.zone = (Γ i).zone := ⟨g,e⟩
  unfold lookup
  rw [dite_eq_left p]
  exact congrArg _ (h.eq _ _ (by rw [e.symm.trans p.choose_spec];exact h.axis _))

theorem Directory.index (h : Directory Γ j key) (f : First κ j door)
    (w : Carries κ 0 c) (v : Sites Γ key time (lookup Γ key) c)
    (count : κ.count = c.nodes) (covered : ∀ g, j g ∈ c.hidden) :
    ∃ d a S, Motion c d ∧ Sequence Γ (post Γ door) (inset Γ door key) time 0 0 d a S ∧
      post Γ door c.nodes = a.nodes := by
  obtain ⟨d,u,s⟩ := standard (lookup Γ key) c
  obtain ⟨_,_,_,_,_,_,_,a⟩ := w
  obtain ⟨_,e,b,_,t,_⟩ := u.props
  have read : Carries κ 0 d := ⟨_,_,_,_,_,_,_,u.keeps F a⟩
  have sites : Sites Γ key time (lookup Γ key) d :=
    fun l b h => v l b ((t _ _).mpr h)
  rw [e] at covered
  obtain ⟨β,S,r,q⟩ := write_all h f s read sites (count.trans b) covered
  exact ⟨_,_,_,u,r,by rw [b];exact q⟩

end NR53.Wedge.Spin.Deferred.Ledger.Columns
