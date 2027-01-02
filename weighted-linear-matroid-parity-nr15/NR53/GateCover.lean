import NR53.GateRelay
import NR53.GateOne

/-! Embedding the old candidates, ordinary column pairs and auxiliary gate pairs disjointly in the two-terminal instance. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Force
open Matrix Finset Skew Skew.Fan Rack Ordinary
variable {F I A H P : Type} [Field F]
  {B : Matrix (Bool ⊕ I) (Bool ⊕ I) F} {ρ : Bool → Bool}
  {Q : Set Bool} {X : Set I}

section
variable {d : Fan I A H} {f : P × Bool → I} {L : Set P} {C : Set A}

def fan (d : Fan I A H) : Fan (Place I) A H where
  pos j := .inl (.inr (d.pos j))
  inj := fun _ _ h => d.inj (Sum.inr.inj (Sum.inl.inj h))
  side := d.side
  row := d.row

abbrev Slot (P : Type) := ((P ⊕ Bool) × Bool) ⊕ Bool

def place (ρ : Bool → Bool) (f : P × Bool → I) : Slot P → Place I
  | .inl (.inl i,b) => .inl (.inr (f (i,b)))
  | .inl (.inr i,false) => if ρ i then .inr ((i,true),true) else .inl (.inl i)
  | .inl (.inr i,true) => .inr ((i,false),true)
  | .inr i => if ρ i then .inl (.inl i) else .inr ((i,false),false)

theorem place_inj (ρ : Bool → Bool) (v : Function.Injective f) :
    Function.Injective (place ρ f) := by
  rintro (⟨i|k,(_|_)⟩|i) (⟨j|l,(_|_)⟩|j) h
  all_goals simp [place,v.eq_iff] at h ⊢
  all_goals try split_ifs at h
  all_goals grind

theorem away (ρ : Bool → Bool) (l : ∀ j k, d.pos j ≠ f k) (j : A) (s : Slot P) :
    (fan d).pos j ≠ place ρ f s := by
  rcases s with ⟨i|i,b⟩|i
  · simp [place,fan,l]
  · cases b <;> cases e : ρ i <;> simp [place,fan,e]
  · cases e : ρ i <;> simp [place,fan,e]

/-! The real support retained by both fixed-terminal reductions, including pure pairs and grouped axes. -/
section
variable {W : Set (P ⊕ Bool)}

def support (d : Fan I A H) (f : P × Bool → I) (L : Set P) (C : Set A) :=
  f '' {x | x.1 ∈ L} ∪ d.pos '' C

def slots (W : Set (P ⊕ Bool)) : Set (Slot P) :=
  {i | Sum.elim (fun x => x.1 ∈ W) (fun _ => True) i}

def inserted (ρ : Bool → Bool) (L : Set P) : Set (P ⊕ Bool) :=
  {v | Sum.elim (· ∈ L) (· ∈ needed ρ) v}

theorem cover (ρ : Bool → Bool) (d : Fan I A H) (f : P × Bool → I)
    (W : Set (P ⊕ Bool)) (C : Set A) :
    place ρ f '' slots W ∪ (fan d).pos '' C =
      taken ρ (Sum.inr ⁻¹' W) (support d f (Sum.inl ⁻¹' W) C) := by
  apply Set.Subset.antisymm
  · rintro _ (⟨(⟨x|x,(_|_)⟩|x),s,rfl⟩|⟨b,c,rfl⟩)
    · exact .inl ⟨(x,false),s,rfl⟩
    · exact .inl ⟨(x,true),s,rfl⟩
    · change Sum.inr x ∈ W at s
      cases z : ρ x <;> simp [place,taken,z,s]
    · exact s
    · cases z : ρ x <;> simp [place,taken,z]
    · exact .inr ⟨b,c,rfl⟩
  · rintro ((i|x)|⟨⟨i,(_|_)⟩,(_|_)⟩) g
    · by_cases e : ρ i = true
      · exact .inl ⟨.inr i,trivial,by simp [place,e]⟩
      · have s : ρ i = true ∨ Sum.inr i ∈ W := g
        exact .inl ⟨.inl (.inr i,false),s.resolve_left e,by simp [place,e]⟩
    · change x ∈ support _ _ _ _ at g
      rcases g with ⟨⟨p,b⟩,s,rfl⟩|⟨j,s,rfl⟩
      · exact .inl ⟨.inl (.inl p,b),s,rfl⟩
      · exact .inr ⟨j,s,rfl⟩
    · change ρ i = false at g
      exact .inl ⟨.inr i,trivial,by simp [place,g]⟩
    · exact .inl ⟨.inl (.inr i,true),g,rfl⟩
    · contradiction
    · change ρ i = true ∧ Sum.inr i ∈ W at g
      exact .inl ⟨.inl (.inr i,false),g.2,by simp [place,g.1]⟩

end

end

/-! Explicit formula for the support obtained by dropping the auxiliary pairs and both fixed rows from an ordinary answer. -/
section
variable {x : Loom F} {d : Fan I (Fin x.a) (Fin x.h)} {f : P × Bool → I}
  {a : ArrayFor (fan d) (Fin x.c) x.tray}
  {e : Fin x.c ≃ (P ⊕ Bool)} {u : ↥(loose x.r x.k) ≃ Bool}
  {W : Set (Fin x.c)} {C : Set (Fin x.a)}

section

structure Fits (a : ArrayFor (fan d) (Fin x.c) x.tray)
    (e : Fin x.c ≃ (P ⊕ Bool)) (u : ↥(loose x.r x.k) ≃ Bool)
    (ρ : Bool → Bool) (f : P × Bool → I) : Prop where
  pair : ∀ i b, a.free (.inl (i,b)) = place ρ f (.inl (e i,b))
  unit : ∀ i, a.free (.inr i) = place ρ f (.inr (u i))

def winners (e : Fin x.c ≃ (P ⊕ Bool)) (W : Set (Fin x.c)) : Set P :=
  Sum.inl ⁻¹' (e '' W)

omit [Field F] in
theorem Fits.root (v : Fits a e u ρ f) (W : Set (Fin x.c)) (C : Set (Fin x.a)) :
    a.root W C ∅ =
      taken ρ (Sum.inr ⁻¹' (e '' W)) (support d f (winners e W) C) := by
  unfold winners
  rw [← cover]
  unfold Arraying.root
  congr 1
  apply Set.Subset.antisymm
  · rintro _ ⟨(⟨i,b⟩|i),m,rfl⟩
    · exact ⟨.inl (e i,b),⟨i,m,rfl⟩,(v.pair i b).symm⟩
    · exact ⟨.inr (u i),trivial,(v.unit i).symm⟩
  · rintro _ ⟨(⟨j,b⟩|i),m,rfl⟩
    · obtain ⟨l,q,rfl⟩ := (show j ∈ e '' W from m)
      exact ⟨.inl (l,b),q,v.pair _ _⟩
    · obtain ⟨j,rfl⟩ := u.surjective i
      exact ⟨.inr j,mem_sdiff.mpr ⟨j.property,notMem_empty _⟩,v.unit _⟩

def Valid (B : Matrix (Bool ⊕ I) (Bool ⊕ I) F) (d : Fan I A H)
    (f : P × Bool → I) (L : Set P) (C : Set A) [Fintype I] [DecidableEq I] :=
  Arraying.allowed d C ∧ NonsingularOn B (actual (support d f L C))

variable [Fintype I] [DecidableEq I]

theorem Fits.accept (v : Fits a e u ρ f)
    (b : Arraying.allowed (fan d) C)
    (r : NonsingularOn (relay (Bool × Bool) B) (a.root W C ∅)) :
    Valid B d f (winners e W) C := by
  rw [v.root] at r
  exact ⟨b,(reduce.mp r).2⟩

theorem Fits.provide (v : Fits a e u ρ f) {L : Set P} (b : Valid B d f L C) :
    a.reaches (relay (Bool × Bool) B) ∅ := by
  refine ⟨empty_subset _,e ⁻¹' inserted ρ L,C,b.1,?_⟩
  rw [v.root,winners,Set.image_preimage_eq _ e.surjective,reduce]
  exact ⟨rfl,b.2⟩

end

/-! An exact witness and infeasibility decision for two prescribed terminals, allowing both to be columns. -/
section
variable [Fintype I] [DecidableEq I] [DecidableEq F]
  {m : Format (Place I) (Key (Fin x.a) (Fin x.h)) F (relay (Bool × Bool) B) x.2.1}
  {o : x.Index (fan d)}

theorem Fits.exact (v : Fits a e u ρ f) (g : Loom.Describes x (fan d) o a m)
    (s : x.s = 2) (b : Alt B) :
    (x.left x.one = ∅ ↔ ∃ L C, Valid B d f L C) ∧
    (x.left x.one = ∅ → Valid B d f (winners e (x.pureChoices x.one)) (x.picked x.one)) := by
  have p := alternating b
  have y := g.one p s
  have l : x.left x.one = ∅ → Valid B d f (winners e (x.pureChoices x.one)) (x.picked x.one) := by
    intro r
    apply v.accept y.2.1
    rw [← r]
    exact y.2.2.1
  exact ⟨⟨fun r => ⟨_,_,l r⟩,fun ⟨_,_,z⟩ => (g.both p s).mpr (v.provide z)⟩,l⟩

end

end

end NR53.Force
