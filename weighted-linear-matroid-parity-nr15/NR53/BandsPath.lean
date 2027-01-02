import NR53.BandsTree

/-! The support of every broad descendant is nested in the parent and contains a row. Lifting a wide support works for any new head. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Bands
open Finset Matrix Module Skew Skew.Hubs Front Wedge Classical Packing
variable {F : Type} [Field F] {n : ℕ} {γ : Fin n → Bool}
  {p s : Fin n → ℤ} {h h' : Fin n → Pile F} {i j : Fin n}
  {L : Set (Fin n)}
  {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {o : H → Prop}
variable {K T V : Set (Fin n)} {k a c : Fin n}

inductive Seen : (Fin n → Pile F) → Set (Fin n) → Fin n → Set (Fin n) → Fin n → Prop
  | self {h : Fin n → Pile F} {L : Set (Fin n)} {j : Fin n} : Seen h L j L j
  | child {h : Fin n → Pile F} {L T : Set (Fin n)} {j k a : Fin n}
      (room : ∀ i ∈ L, 0 < (h i).2.1) (has : (childAt h L k).Nonempty)
      (next : Seen (lower h) (childAt h L k) k T a) : Seen h L j T a

theorem Seen.sub (w : Seen h L j T a) : T ⊆ L := by
  induction w with
  | self => exact Set.Subset.rfl
  | child _ _ _ ih => exact fun _ t => (ih t).1

theorem Seen.hit (w : Seen h L j T a) (t : Tree γ h L j) : a ∈ T ∧ binary γ T := by
  induction w with
  | self => exact ⟨t.here,t.thin.small⟩
  | child r p _ ih => exact ih (t.down p r)

theorem lift_wide (b : IndexStack.wide a T) (e : a ∈ T) (u : T ⊆ L) (j : Fin n) :
    IndexStack.wide j L := by
  obtain ⟨p,q,w,y,pa,qa,pq⟩ := b
  by_cases l : p = j
  · exact ⟨q,a,u y,u e,pq.symm.trans_eq l,pa.symm.trans_eq l,qa⟩
  by_cases v : q = j
  · exact ⟨p,a,u w,u e,l,qa.symm.trans_eq v,pa⟩
  exact ⟨p,q,u w,u y,l,v,pq⟩

theorem Seen.row (s : Seen h L j T a) (t : Tree γ h L j) (b : IndexStack.wide a T) :
    ∃ i ∈ T, γ i = true := by
  obtain ⟨p,q,r,u,pa,qa,pq⟩ := b
  obtain ⟨e,m⟩ := s.hit t
  by_contra! h
  obtain ⟨x,y,l⟩ := m (fun i z => Bool.eq_false_iff.mpr (h i z))
  have := l p r
  have := l q u
  have := l a e
  grind

theorem Seen.path (w : Seen h L j T a) (s : Tree γ h L j)
    (b : IndexStack.wide a T) (r : agree γ L T) : linked γ a j := by
  induction w with
  | self => exact .inl rfl
  | @child h L T j k a room has next ih =>
    have t := s.down has room
    have e := lift_wide b (next.hit t).1 next.sub k
    have z := ih t b (fun i y => r i y.1)
    cases s with
    | flat g _ v => exact ((room _ g).ne (v _ g).symm).elim
    | more _ _ _ _ _ rule =>
      exact z.trans (rule k e (fun i y q => next.sub (r i y q)))

/-! Two intersecting recorded branches are nested, including ties of supports. Equal row sets on the same side determine the same pivot. -/
def joins (γ : Fin n → Bool) (T V : Set (Fin n)) (a c : Fin n) :=
  T ⊆ V ∧ (agree γ V T → linked γ a c)

theorem Seen.compare (u : Seen h L j T a) (v : Seen h L j V c) (t : Tree γ h L j)
    (p : IndexStack.wide a T) (q : IndexStack.wide c V) (x : i ∈ T) (y : i ∈ V) :
    joins γ T V a c ∨ joins γ V T c a := by
  induction u generalizing V c with
  | self => exact .inr ⟨v.sub,v.path t q⟩
  | @child h L T j k a room has next ih =>
    cases v with
    | self =>
      have w := Seen.child (j:=j) room has next
      exact .inl ⟨w.sub,w.path t p⟩
    | @child _ _ V _ l c _ _ w =>
      have eq : k = l := Fin.ext (((next.sub x).2).symm.trans (w.sub y).2)
      subst l
      exact ih w (t.down has room) p q x y

def recorded (R : Hubs D H) (h : Fin n → Pile F) (T : Set (Fin n)) (a : Fin n) :=
  IndexStack.wide a T ∧ ∃ k, Seen h {i | R.ofAxis i = k} (R.hub k) T a

theorem recorded.row (u : recorded R h T a) (t : Forest R h γ) :
    ∃ i ∈ T, γ i = true := by
  obtain ⟨p,k,w⟩ := u
  exact w.row (t k) p

theorem recorded.compare (u : recorded R h T a) (v : recorded R h V c)
    (t : Forest R h γ) (x : i ∈ T) (y : i ∈ V) :
    joins γ T V a c ∨ joins γ V T c a := by
  obtain ⟨p,k,w⟩ := u
  obtain ⟨q,l,w'⟩ := v
  have e : k = l := (show R.ofAxis i = k from w.sub x).symm.trans (w'.sub y)
  subst l
  exact w.compare w' (t k) p q x y

def rows (γ : Fin n → Bool) (T : Set (Fin n)) :=
  univ.filter fun i => i ∈ T ∧ γ i = true

theorem in_rows : i ∈ rows γ T ↔ i ∈ T ∧ γ i = true := by simp [rows]

theorem rows_sub (u : T ⊆ V) : rows γ T ⊆ rows γ V :=
  fun _ r => in_rows.mpr ⟨u (in_rows.mp r).1,(in_rows.mp r).2⟩

theorem recorded.same (u : recorded R h T a) (v : recorded R h V c)
    (t : Forest R h γ) (e : rows γ T = rows γ V) (s : γ a = γ c) : a = c := by
  have l : agree γ T V := fun i x q => (in_rows.mp (e ▸ in_rows.mpr ⟨x,q⟩ : i ∈ rows γ V)).1
  have r : agree γ V T := fun i x q => (in_rows.mp (e.symm ▸ in_rows.mpr ⟨x,q⟩ : i ∈ rows γ T)).1
  obtain ⟨i,p,q⟩ := u.row t
  rcases u.compare v t p (l i p q) with b|b
  · rcases b.2 r with j|⟨x,y⟩
    · exact j
    · simp [s,y] at x
  · rcases b.2 l with j|⟨x,y⟩
    · exact j.symm
    · simp [s,x] at y

end NR53.Phys.Bands
