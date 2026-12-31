import Rank2.Internal.Tickets

/-! Invariants for the two growth phases. Every obligation is a
single quadruple or a reversal of a single quadruple. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star

abbrev Parents (m : ℕ) := Bool → Fin m → Fin m
abbrev Count := Bool → ℕ
abbrev Slots (m : ℕ) := Fin 4 → Fin m
abbrev Corners := Tag × Tag × Tag × Tag
abbrev Labels (m : ℕ) := Corners ⊕ (Key × Fin m) ⊕ (Bool × Fin m) ⊕ Fin m
abbrev Query (m : ℕ) := Bool × Labels m

variable {m : ℕ} {K : Type} [Field K] {W Z Y : Cells m K}
    {V : Set (Fin m)} {l i j p q k x y z : Fin m} {u : Bool} {T : Ticket m}
    {f : Parents m} {n : Count}

structure Pace (W Z : Cells m K) (V : Set (Fin m)) (T : Ticket m) (f : Parents m)
    (n : Count) : Prop where
  draft : Draft W V T.sites
  kept : Keeps W Z (Set.range T.sites)
  valid : T.Valid Z V
  inside : ∀ u i, f u i ∈ V
  count : ∀ u, n u ≤ m
  trees : ∀ u, Climb Z u (T.root u) (T.other u) (T.path u) (f u) (n u)

def boundary (s : Names m) (k x : Fin m) := if x = k then s 0 else x

def slot (k : Fin m) (T : Ticket m) (f : Parents m) : Labels m → Slots m
  | .inl (a,b,c,d) => ![T.sites a,T.sites b,T.sites c,T.sites d]
  | .inr (.inl (d,l)) =>
    if d.2 then ![T.sites d.1,T.b d l,T.a d l,T.b d l]
    else ![T.sites d.1,T.a d l,T.b d l,T.a d l]
  | .inr (.inr (.inl (u,l))) => ![f u l,T.path u l,f u l,T.path u l]
  | .inr (.inr (.inr x)) => fun _ => boundary T.sites k x

def rev (s : Slots m) : Slots m := ![s 1,s 0,s 3,s 2]

def query (k : Fin m) (T : Ticket m) (f : Parents m) (e : Query m) :=
  if e.1 then slot k T f e.2 else rev (slot k T f e.2)

def Retained (k : Fin m) (T : Ticket m) (f : Parents m) (W Z : Cells m K) :=
  ∀ e, let d := query k T f e; Retain W Z (d 0) (d 1) (d 2) (d 3)

theorem Pace.begin (h : Draft W V T.sites) (ht : T.Valid W V) :
    Pace W W V T (fun u _ => T.root u) (fun _ => 0) where
  draft := h
  kept := fun _ _ _ _ _ _ _ _ => retain_refl .. 
  valid := ht
  inside := fun u _ => h.sub (index u)
  count := fun _ => Nat.zero_le _
  trees := fun u => Climb.first (h.seed u) _ _

theorem Pace.slot_mem (h : Pace W Z (leaves k) T f n) (e : Labels m) (i : Fin 4) :
    slot k T f e i ∈ leaves k := by
  rcases e with ⟨a,b,c,d⟩|⟨d,l⟩|⟨u,l⟩|x
  · rw [slot]
    exact quad (h.draft.sub a) (h.draft.sub b) (h.draft.sub c) (h.draft.sub d) _ ⟨i,rfl⟩
  · rw [slot]; split
    · exact quad (h.draft.sub d.1) (h.valid.child d l) (h.valid.parent d l)
        (h.valid.child d l) _ ⟨i,rfl⟩
    · exact quad (h.draft.sub d.1) (h.valid.parent d l) (h.valid.child d l)
        (h.valid.parent d l) _ ⟨i,rfl⟩
  · rw [slot]
    exact quad (h.inside u l) (h.valid.child (index u,true) l)
      (h.inside u l) (h.valid.child (index u,true) l) _ ⟨i,rfl⟩
  · by_cases he : x = k
    · simpa [slot,boundary,he] using h.draft.sub 0
    · simp [slot,boundary,he,leaves]

theorem Pace.query_mem (h : Pace W Z (leaves k) T f n) (e : Query m) (i : Fin 4) :
    query k T f e i ∈ leaves k := by
  rw [query]
  split
  · exact h.slot_mem e.2 i
  · exact quad (h.slot_mem e.2 1) (h.slot_mem e.2 0) (h.slot_mem e.2 3)
      (h.slot_mem e.2 2) _ ⟨i,rfl⟩

theorem Retained.keeps (h : Retained k T f W Z) : Keeps W Z (Set.range T.sites) := by
  rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ _ ⟨c,rfl⟩ _ ⟨d,rfl⟩
  exact h (true,.inl (a,b,c,d))

theorem Retained.tickets (h : Retained k T f W Z) (ht : T.Valid W V) :
    T.Valid Z V := by
  rintro ⟨i,d⟩
  apply (ht (i,d)).change
  intro l
  cases d
  · exact Retain.points (h (true,.inr (.inl ((i,false),l))))
      (h (false,.inr (.inl ((i,false),l))))
  · exact Retain.points (h (true,.inr (.inl ((i,true),l))))
      (h (false,.inr (.inl ((i,true),l))))

theorem Retained.edge (h : Retained k T f W Z) (u : Bool) (l : Fin m) :
    Color W u (f u l) (T.path u l) → Color Z u (f u l) (T.path u l) :=
  Retain.both (h (true,.inr (.inr (.inl (u,l)))))
    (h (false,.inr (.inr (.inl (u,l)))))

theorem Pace.move (h : Pace W Z V T f n) (hr : Retained k T f Z Y) :
    Pace W Y V T f n := by
  refine ⟨h.draft,h.kept.trans hr.keeps,hr.tickets h.valid,h.inside,h.count,?_⟩
  intro u
  have ht := h.trees u
  refine ⟨?_,fun l hl => ⟨(ht.2 _ hl).1,hr.edge u l (ht.2 _ hl).2⟩⟩
  have h₁ : T.root u ∈ Set.range T.sites := ⟨index u,rfl⟩
  have h₂ : T.other u ∈ Set.range T.sites := by
    unfold Ticket.other mate
    split
    · exact ⟨3,rfl⟩
    · split
      · exact ⟨1,rfl⟩
      · exact ⟨0,rfl⟩
  exact Retain.both (hr.keeps _ h₁ _ h₂ _ h₁ _ h₂) (hr.keeps _ h₂ _ h₁ _ h₂ _ h₁) ht.1

def extend (f : Parents m) (u : Bool) (l x : Fin m) :=
  Function.update f u (Function.update (f u) l x)

theorem Pace.extend (h : Pace W Z V T f n) (hl : n u = l.val)
    (hx : x ∈ terrain (T.root u) (T.other u) (T.path u) l.val)
    (hc : Color Z u x (T.path u l)) :
    Pace W Z V T (Star.extend f u l x) (Function.update n u (l.val+1)) := by
  refine ⟨h.draft,h.kept,h.valid,?_,?_,?_⟩
  · intro v i
    by_cases he : v = u
    · subst v
      rw [Star.extend,Function.update_self]
      by_cases hi : i = l
      · subst i
        rw [Function.update_self]
        exact (h.valid.tour u).terrain (h.draft.sub (index u)) l.isLt.le hx
      rw [Function.update_of_ne hi]; exact h.inside _ _
    rw [Star.extend,Function.update_of_ne he]; exact h.inside _ _
  · intro v
    by_cases he : v = u
    · subst v; rw [Function.update_self]; exact l.isLt
    rw [Function.update_of_ne he]; exact h.count _
  · intro v
    by_cases he : v = u
    · subst v
      rw [Star.extend,Function.update_self,Function.update_self]
      have ht := h.trees u
      rw [hl] at ht
      exact ht.next hx hc
    rw [Star.extend,Function.update_of_ne he,Function.update_of_ne he]; exact h.trees _

theorem Pace.finish (h : Pace W Z V T f (fun _ => m)) (hg : Paint Z V) :
    BothColors Z V := by
  refine ⟨hg,⟨_,h.draft.sub 0,_,h.draft.sub 1,h.draft.red⟩,?_⟩
  intro u
  have ht := (h.trees u).connected
  rwa [(h.valid.tour u).final (h.draft.sub (index u))] at ht

end Rank2.Internal.Star
