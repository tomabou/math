import NR53.WideLabColumnsDoors
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested.Cut.ReserveSplit.Queue
open Ledger.Columns
open Matrix Finset Module Skew Upper.Align
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {m : ℕ} {V : Type} {wt : V → ℕ} [Fintype V] [DecidableEq V]
  {Γ : V → Spin.Structure (Fin m)}
  {c d : Upper (Fin m)} {a b : Spin.Structure (Fin m)}
  {j : V → Fin m} {door key : V → ℕ} {time : V → ℤ}
  {o k r : ℕ} {g : V} {l : ℤ}
  {κ : Archive F (Fin m)}
  {S R : Finset V}
  {ls rs : List (ℤ × Spin.Structure (Fin m))}
  {code : ℤ × Spin.Structure (Fin m) → ℕ}

def start (wt : V → ℕ) (door : V → ℕ) (o : ℕ) :=
  o + ∑ g with door g < o, wt g
def post (wt : V → ℕ) (door : V → ℕ) (o : ℕ) :=
  start wt door o + ∑ g with door g = o, wt g
def inset (wt : V → ℕ) (door key : V → ℕ) (g : V) :=
  start wt door (door g) + ∑ h with door h = door g ∧ key h < key g, wt h

theorem start_zero : start wt door 0 = 0 := by simp [start]

theorem start_one (wt : V → ℕ) (door : V → ℕ) (o : ℕ) :
    start wt door (o+1) = post wt door o + 1 := by
  have h : (univ.filter fun g => door g < o+1) =
      (univ.filter fun g => door g < o) ∪ (univ.filter fun g => door g = o) := by
    ext
    simp only [mem_union,mem_filter,mem_univ,true_and]
    omega
  unfold post start
  rw [h,sum_union (disjoint_filter.mpr (by intro i _;omega))]
  omega

section
variable (f : First κ j door)
include f
theorem real_not_hit (w : Window κ j door o (.real a)) (h : k < a.nodes) :
    post wt door (o+k) = start wt door o + k := by
  have t (g) (b : door g < o+k+1) : door g < o := by
    by_contra! x
    have z : door g < o+(Upper.real a).nodes := by change door g < o+a.nodes;omega
    exact w.only g (w.hit f x z)
  have l : (univ.filter fun g => door g < o+k+1) = univ.filter fun g => door g < o := by
    ext
    simp only [mem_filter,mem_univ,true_and]
    exact ⟨t _,by omega⟩
  have s := start_one wt door (o+k)
  unfold start at s ⊢
  rw [l] at s
  omega

end

/-- Read the old records, inserting one or zero new records for each named leaf. -/
inductive Plan (wt : V → ℕ) (Γ : V → Spin.Structure (Fin m)) (top : ℕ → ℕ)
    (bottom : V → ℕ) (time : V → ℤ) :
    ℕ → ℕ → Upper (Fin m) → ℕ → Finset V → Prop
  | real {o idx : ℕ} {a : Spin.Structure (Fin m)}
      (u : ∀ j < a.nodes, top (o+j) = idx+j) :
      Plan wt Γ top bottom time o idx (.real a) a.nodes ∅
  | cut {o idx : ℕ} {a : Spin.Structure (Fin m)} {l : ℤ} {g : V}
      (v : a.zone = (Γ g).zone) (h : bottom g = idx) (u : time g = l) :
      Plan wt Γ top bottom time o idx (.cut l a) (wt g) {g}
  | merge {o idx a b : ℕ} {c d : Upper (Fin m)} {S T : Finset V}
      (u : Plan wt Γ top bottom time o idx c a S)
      (v : Plan wt Γ top bottom time (o+c.nodes) (idx+a) d b T)
      (sep : Disjoint S T) :
      Plan wt Γ top bottom time o idx (.merge c d) (a+b) (S ∪ T)
  | rise {o idx a : ℕ} {c : Upper (Fin m)} {l : ℤ} {S : Finset V}
      (u : Plan wt Γ top bottom time o idx c a S)
      (v : top (o+c.nodes) = idx+a) :
      Plan wt Γ top bottom time o idx (.rise l c) (a+1) S

theorem live {top : ℕ → ℕ} {bottom : V → ℕ}
    (h : Directory Γ j key) (u : Plan wt Γ top bottom time o k c r S)
    (g : V) (v : g ∈ S) : j g ∈ c.zone := by
  induction u with
  | real => exact False.elim (notMem_empty _ v)
  | cut e =>
    obtain rfl := mem_singleton.mp v
    simp only [Upper.zone,Upper.full,Structure.zone,e,h.axis]
  | merge _ _ _ x y => exact Or.imp x y (mem_union.mp v)
  | rise _ _ x => exact x v

def Written (wt : V → ℕ) (Γ : V → Spin.Structure (Fin m)) (j : V → Fin m)
    (door key : V → ℕ) (time : V → ℤ) (o : ℕ) (c : Upper (Fin m)) :=
  ∃ a S, Plan wt Γ (post wt door) (inset wt door key) time o (start wt door o) c a S ∧
    start wt door o + a = start wt door (o+c.nodes) ∧
    ∀ g, j g ∈ c.zone → door g < o+c.nodes

theorem Written.join (h : Directory Γ j key) (u : Written wt Γ j door key time o c)
    (v : Written wt Γ j door key time (o+c.nodes) d) (a : Disjoint c.zone d.zone) :
    Written wt Γ j door key time o (.merge c d) := by
  obtain ⟨α,S,w,y,s⟩ := u
  obtain ⟨β,T,x,z,t⟩ := v
  rw [← y] at x
  refine ⟨_,_,w.merge x (Finset.disjoint_left.mpr (fun {g} p q =>
    Set.disjoint_left.mp a (live h w g p) (live h x g q))),?_,?_⟩
  · rw [Upper.nodes,← add_assoc,y,← add_assoc,z]
  intro g r
  rw [Upper.nodes,← add_assoc]
  exact Or.elim r (fun p => (s _ p).trans_le (Nat.le_add_right _ _)) (t g)


def SoFar (wt : V → ℕ) (Γ : V → Spin.Structure (Fin m)) (j : V → Fin m)
    (door key : V → ℕ) (time : V → ℤ) (code : ℤ × Spin.Structure (Fin m) → ℕ)
    (o k : ℕ) (c : Upper (Fin m)) (ls : List (ℤ × Spin.Structure (Fin m))) :=
  ∃ a S T, Plan wt Γ (post wt door) (inset wt door key) time o (start wt door o) c a S ∧
    start wt door o + a = start wt door k + ∑ g ∈ T, wt g ∧
    (∀ g, g ∈ T ↔ door g = k ∧ j g ∈ c.zone) ∧
    ∀ g ∈ T, ∃ t ∈ ls, key g = code t

theorem SoFar.begin (u : Written wt Γ j door key time o c) :
    SoFar wt Γ j door key time code o (o+c.nodes) c [] := by
  obtain ⟨a,S,t,e,h⟩ := u
  refine ⟨_,_,∅,t,by simp [e],?_,fun g x => False.elim (notMem_empty _ x)⟩
  intro g
  simp only [notMem_empty,false_iff]
  exact fun a => (h g a.2).ne a.1

theorem front (h : Directory Γ j key) (y : ∀ i, i ∈ S ↔ door i = k ∧ j i ∈ c.zone)
    (e : j g ∉ c.zone) (u : door g = k)
    (small : ∀ p ∈ S, key p ≤ key g)
    (large : ∀ i, door i = k → j i ∉ c.zone → key g ≤ key i) :
    inset wt door key g = start wt door k + ∑ p ∈ S, wt p := by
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
    (v : SoFar wt Γ j door key time code o k c ls)
    (id : b.zone = (Γ g).zone) (date : time g = l)
    (name : key g = code (l,b)) (t : door g = k) (d : Disjoint c.zone b.zone)
    (small : ∀ i ∈ ls, code i ≤ code (l,b))
    (large : ∀ p, door p = k → j p ∉ c.zone → key g ≤ key p) :
    SoFar wt Γ j door key time code o k (.merge c (.cut l b)) (ls++[(l,b)]) := by
  obtain ⟨a,S,T,e,n,y,x⟩ := v
  have out : j g ∉ c.zone :=
    fun r => Set.disjoint_left.mp d r (by rw [id];exact h.axis _)
  have low : ∀ p ∈ T, key p ≤ key g := by
    intro p b₀
    obtain ⟨i,r,q⟩ := x p b₀
    rw [q,name]
    exact small _ r
  have z  := front (wt:=wt) h y out t low large
  rw [← n] at z
  have u : g ∉ T := fun r => out ((y _).mp r).2
  refine ⟨_,_,insert g T,e.merge (.cut id z date) (Finset.disjoint_singleton_right.mpr
      (fun p => out (live h e _ p))),?_,?_,?_⟩
  · rw [sum_insert u,← add_assoc,n]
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
    (v : Ledger.Columns.Sites Γ key time code (footer c ls))
    (low : ∀ g, j g ∈ (footer c ls).zone → door g ≤ o+c.nodes)
    (high : ∀ g, door g = o+c.nodes → j g ∉ (footer c ls).zone →
      ∀ i ∈ ls, code i ≤ key g)
    (base : Window κ j door o c → Ledger.Columns.Sites Γ key time code c → Written wt Γ j door key time o c) :
    SoFar wt Γ j door key time code o (o+c.nodes) (footer c ls) ls := by
  induction ls using List.reverseRecOn with
  | nil => exact SoFar.begin (base w v)
  | append_singleton ls x ih =>
    obtain ⟨l,b⟩ := x
    rw [by_append] at w v low high ⊢
    change Window κ j door o (.merge (footer c ls) (.cut l b)) at w
    change Ledger.Columns.Sites Γ key time code (.merge (footer c ls) (.cut l b)) at v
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
    (v : Ledger.Columns.Sites Γ key time code (footer c ls))
    (low : ∀ g, j g ∈ (footer c ls).zone → door g ≤ o+(footer c ls).nodes)
    (high : ∀ g, door g = o+(footer c ls).nodes → j g ∈ (footer c ls).zone)
    (base : Window κ j door o c → Ledger.Columns.Sites Γ key time code c → Written wt Γ j door key time o c) :
    ∃ a S, Plan wt Γ (post wt door) (inset wt door key) time o (start wt door o)
      (footer c ls) a S ∧ post wt door (o+(footer c ls).nodes) = start wt door o + a := by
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
    (w : Window κ j door o c) (v : Ledger.Columns.Sites Γ key time code c) :
    Written wt Γ j door key time o c := by
  induction s generalizing o with
  | real a =>
    refine ⟨a.nodes,∅,.real (fun i r => real_not_hit f w r),?_,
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
    · rw [Upper.nodes,← add_assoc,← add_assoc,start_one,e]
    intro g z
    rw [Upper.nodes,← add_assoc]
    exact Nat.lt_succ_of_le (r g z)

theorem write_all (h : Directory Γ j key) (f : First κ j door) (s : Sorted code c)
    (w : Ledger.Columns.Carries κ 0 c) (v : Ledger.Columns.Sites Γ key time code c)
    (count : κ.count = c.nodes) (covered : ∀ g, j g ∈ c.hidden) :
    ∃ a S, Plan wt Γ (post wt door) (inset wt door key) time 0 0 c a S ∧
      post wt door c.nodes = a := by
  obtain ⟨c,ls,rfl,x,y⟩ := s
  have z : Window κ j door 0 (footer c ls) :=
    ⟨w,by rw [zero_add,count],fun _ _ => Nat.zero_le _,fun g _ => covered g⟩
  have k := write_end (wt:=wt) h f y z v (fun i _ => by rw [zero_add,← count];exact (f i).1)
      (fun i _ => (footer c ls).hidden_subset (covered i)) (write_core h f x)
  simpa only [start_zero,zero_add] using k

theorem index (h : Directory Γ j key) (f : First κ j door)
    (w : Ledger.Columns.Carries κ 0 c) (v : Ledger.Columns.Sites Γ key time (lookup Γ key) c)
    (count : κ.count = c.nodes) (covered : ∀ g, j g ∈ c.hidden) :
    ∃ d a S, Motion c d ∧ Plan wt Γ (post wt door) (inset wt door key) time 0 0 d a S ∧
      post wt door c.nodes = a := by
  obtain ⟨d,u,s⟩ := standard (lookup Γ key) c
  obtain ⟨_,_,_,_,_,_,_,a⟩ := w
  obtain ⟨_,e,b,_,t,_⟩ := u.props
  have read : Ledger.Columns.Carries κ 0 d := ⟨_,_,_,_,_,_,_,u.keeps F a⟩
  have sites : Ledger.Columns.Sites Γ key time (lookup Γ key) d :=
    fun l b h => v l b ((t _ _).mpr h)
  rw [e] at covered
  obtain ⟨β,S,r,q⟩ := write_all (wt:=wt) h f s read sites (count.trans b) covered
  exact ⟨_,_,_,u,r,by rw [b];exact q⟩


end NR53.Wedge.Spin.Deferred.Nested.Cut.ReserveSplit.Queue

