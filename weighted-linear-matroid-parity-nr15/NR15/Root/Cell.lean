import NR15.Root.SparseScan

/-! Numerical component records. Star membership is enforced using
only a sparse two-way hub incidence list. Thus even the first pass
starts from single axes. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS
open NR53 NR15.Run Finset
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {L : I → H} {i j : I} {S T C D M : Finset I} {e : I → ℕ}
  {t : Trial K L} {a : I → Finset I} {p q : Option I}

structure Links (L : I → H) (a : I → Finset I) : Prop where
  localize : ∀ i j, j ∈ a i → L j = L i
  complete : ∀ S, (∀ i ∈ S, a i ⊆ S) → AllOrNone L S

abbrev Cell := Bool × ℕ × Stack
def code (e : I → ℕ) (p : Option I) := p.elim 0 (fun i => e i + 1)

namespace Cell
variable {x y : Cell} {u : Stack} {b : Bool}

def Rep (t : Trial K L) (a : I → Finset I) (e : I → ℕ) (C : Finset I)
    (x : Cell) (p : Option I) :=
  x.2.1 = code e p ∧ ∃ M, Packet t C p M x.1 ∧ Stack.Names e x.2.2 M ∧
    (x.1 = true → ∀ i ∈ C, a i ⊆ C ∪ M)

def Good (t : Trial K L) (a : I → Finset I) (e : I → ℕ) (C : Finset I)
    (x : Cell) := ∃ p, Rep t a e C x p

theorem extend (l : Links L a) (u : Packet t {i} p M true) :
    Packet t {i} p (M ∪ a i) true := by
  refine ⟨u.present,u.lead,u.tied,u.need.join ?_,u.keep,?_⟩
  · intro S h j m r k n
    exact (t.proper h).2.2.1 _ r _ ((l.localize _ _ n).trans (congrArg L (mem_singleton.mp m).symm))
  intro g j m
  obtain ⟨c,k⟩ := u.exterior g j m
  exact ⟨c,fun _ v w => k _ v (fun z => w (mem_union_left _ z))⟩

theorem start (l : Links L a) (d : Stack.Names e u (a i)) (m : t.mark i) :
    Good t a e {i} (true,e i+1,u) := by
  refine ⟨some i,rfl,∅ ∪ a i,extend l (.atom_marked m),by simpa,?_⟩
  intro _ j w k v
  exact mem_union_right _ (mem_union_right _ (by simpa [mem_singleton.mp w] using v))

theorem dark {v : Stack} (l : Links L a) (d : Stack.Names e u (a i)) (m : ¬t.mark i)
    (n : Stack.Names e v (hits K i)) : Good t a e {i} (true,0,Stack.cat v u) :=
  ⟨none,rfl,_,extend l (.atom_shut m),n.cat d,fun _ _ w _ z =>
    mem_union_right _ (mem_union_right _ (by simpa [mem_singleton.mp w] using z))⟩

theorem outside (r : ¬ t.allow i) : Good t a e {i} (false,0,Stack.zero) :=
  ⟨none,rfl,∅,.atom_banned r,Stack.empty _,by simp⟩

def kill (x : Cell) : Cell := (false,x.2)
def trim (x : Cell) : Cell := (x.1,x.2.1,Stack.pop x.2.2)

theorem Good.none (u : Good t a e C x) (h : x.1 = false) (s : t.target S) (v : C ⊆ S) :
    False := by
  obtain ⟨_,_,_,p,_⟩ := u
  exact Bool.noConfusion (h.symm.trans (p.keep S s v))

theorem Good.kill (u : Good t a e C x) (v : ∀ S, t.target S → C ⊆ S → False) :
    Good t a e C (Cell.kill x) := by
  obtain ⟨p,r,M,k,d,_⟩ := u
  refine ⟨p,r,M,?_,d,by simp [Cell.kill]⟩
  exact {k with keep := fun _ h l => (v _ h l).elim,exterior := fun y => by cases y}

theorem Good.trim (u : Good t a e C x) (f : Function.Injective e) (n : 0 < x.2.2.1)
    (g : e i = Stack.top x.2.2) (d : i ∈ C) : Good t a e C (Cell.trim x) := by
  obtain ⟨p,r,M,k,b,w⟩ := u
  obtain ⟨T,h,rfl⟩ := b.tail n f g
  refine ⟨p,r,T,k.drop (subset_insert ..) (insert_subset (mem_union_left _ d)
    subset_union_right),h,?_⟩
  intro a j m z y
  rcases mem_union.mp (w a _ m y) with s|s
  · exact mem_union_left _ s
  rcases mem_insert.mp s with rfl|s
  · exact mem_union_left _ d
  exact mem_union_right _ s

theorem Good.final (u : Good t a e C x) (l : Links L a) (r : x.1 = true)
    (h : x.2.2.1 = 0) (b : C ≠ univ) : Proper L K C := by
  obtain ⟨p,_,M,k,d,w⟩ := u
  have z := d.zero h
  subst M
  refine (r ▸ k : Packet t C p ∅ true).final (empty_subset _) (l.complete C ?_) b
  exact fun i m => by simpa using w r i m

theorem Good.edge (u : Good t a e C x) (v : Good t a e D y) (n : 0 < x.2.2.1)
    (g : e i = Stack.top x.2.2) (f : Function.Injective e) (d : i ∈ D) :
    t.Forces C D := by
  obtain ⟨_,_,_,k,b,_⟩ := u
  obtain ⟨_,_,_,j,_⟩ := v
  obtain ⟨z,m,r⟩ := b.head n
  obtain rfl := f (g.trans r.symm)
  exact k.wants j m d

end Cell
end NR15.Root.DNS
