import FastLDMI.Blocking.Nested

/-! Low scan using only the incident row of each prospective new mate. -/

namespace FastLDMI.Blocking.Layers
open LDMI Pf Finset Records

variable {U K : Type} [Field K] {R : Records U K} {o i x : U}
    {P : Steps U} {t : ℤ} {h : ℕ} {T : Forest.Columns U U} {L : List U}

def extend (P : Steps U) (x i : U) (s : Option (List U)) :=
  match P i with
  | none => s
  | some l => some (x::l)

def follow (P : Steps U) (x : U) (L : List U) := L.foldr (extend P x) (P x)

theorem follow_given {w : List U} (k : follow P x L = some w) :
    P x = some w ∨ ∃ i ∈ L, ∃ l, P i = some l ∧ w = x::l := by
  induction L with
  | nil => exact .inl k
  | cons i L ih =>
    change extend P x i (follow P x L) = _ at k
    cases e : P i with
    | none =>
      rw [extend,e] at k
      rcases ih k with u|⟨j,hj,l,d,g⟩
      · exact .inl u
      exact .inr ⟨j,List.mem_cons_of_mem _ hj,l,d,g⟩
    | some l =>
      simp [extend,e] at k
      exact .inr ⟨_,List.mem_cons_self,l,e,k.symm⟩

theorem follow_missing (k : follow P x L = none) :
    P x = none ∧ ∀ i ∈ L, P i = none := by
  induction L with
  | nil => exact ⟨k,by simp⟩
  | cons i L ih =>
    change extend P x i (follow P x L) = _ at k
    cases e : P i with
    | some => simp [extend,e] at k
    | none =>
      rw [extend,e] at k
      obtain ⟨u,w⟩ := ih k
      exact ⟨u,List.forall_mem_cons.mpr ⟨e,w⟩⟩

def neighbours [DecidableEq U] (R : Records U K) (T : Forest.Columns U U) (t : ℤ) (x : U) :=
  if x ∈ R.E ∧ R.g x = t then (T (R.m x)).2 else []

def descend [DecidableEq U] (R : Records U K) (T : Forest.Columns U U) (P : Steps U)
    (t : ℤ) (x : U) :=
  follow P x (neighbours R T t x)

def Incident (R : Records U K) (T : Forest.Columns U U) :=
  ∀ i x, i ∈ (T x).2 ↔ Edge R.A i x

variable [DecidableEq U]

theorem neigh (g : Incident R T) :
    i ∈ neighbours R T t x ↔ x ∈ R.E ∧ R.g x = t ∧ Edge R.A i (R.m x) := by
  by_cases k : x ∈ R.E ∧ R.g x = t
  · simp [neighbours,k,g _ _]
  simp [neighbours,k]; tauto

theorem Seen.next (p : Seen R o P t) (hi : 2*(t+1) ≤ R.D)
    (lo : R.g o ≤ t) (g : Incident R T) : Seen R o (descend R T P (t+1)) (t+1) where
  valid x l w := by
    rcases follow_given w with u|⟨i,hi',m,v,rfl⟩
    · obtain ⟨a,b⟩ := p.valid x _ u
      exact ⟨a,by omega⟩
    obtain ⟨hx,gx,e⟩ := (neigh g).mp hi'
    have := R.record hx
    have := R.contact e
    exact ⟨(p.valid i _ v).1.step hx (by omega) (by omega) e,le_of_eq gx⟩
  full x gx r := by
    cases z : descend R T P (t+1) x with
    | some L => exact ⟨_,rfl⟩
    | none =>
      obtain ⟨u,d⟩ := follow_missing z
      by_cases e : R.g x ≤ t
      · obtain ⟨L,v⟩ := p.full x e r
        rw [u] at v
        contradiction
      obtain ⟨hx,i,w,k⟩ := (reach_next (by omega) (by omega)).mp r
      have := R.record hx
      have := R.contact k
      obtain ⟨L,v⟩ := p.full i (by omega) w
      rw [d i ((neigh g).mpr ⟨hx,by omega,k⟩)] at v
      contradiction

def seed (o : U) : Steps U := Function.update (fun _ => none) o (some [])

theorem Plane.seed_valid (a : Plane R o h) : Seen R o (seed o) (R.g o) where
  valid x l g := by
    by_cases e : x = o
    · subst x; simp [seed] at g; subst l; exact ⟨Path.start a,le_rfl⟩
    simp [seed,e] at g
  full x gx w := by
    obtain ⟨Q,k⟩ := w
    obtain rfl := (reach_bottom a.base (le_antisymm gx k.order)).mp (show R.Reach o x from ⟨Q,k⟩)
    exact ⟨[],by simp [seed]⟩

end FastLDMI.Blocking.Layers
