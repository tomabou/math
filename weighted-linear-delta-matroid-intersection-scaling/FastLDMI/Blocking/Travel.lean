import FastLDMI.Blocking.Tower

/-!
B10 as a precise specification. A path has two positions at every layer
except its final pair, supplied separately. `strip` describes B11, a
simultaneous reduction of each rectangle and the deletion of two inputs.
-/

namespace FastLDMI.Blocking.Root
open MM

def Web (K : Type) : {n : ℕ} → Shape n → Type
  | _,.base n => Flags n
  | _,@Shape.step m s n => Web K s × Mat K m n

namespace Shape
variable {K : Type} [Field K] {n : ℕ} {s : Shape n}

def flow (K : Type) [Field K] : {n : ℕ} → (s : Shape n) → Web K s → Reach (Fin n)
  | _,.base _,a => Reach.start fun i => a i
  | _,.step s _,w => (s.flow K w.1).push w.2

def Route (K : Type) [Field K] :
    {n : ℕ} → (s : Shape n) → Web K s → Duo n → s.Path → Prop
  | _,.base _,a,u,_ => a u.1 ∧ a u.2 ∧ u.1 ≠ u.2
  | _,.step s _,w,u,a => s.Route K w.1 a.2 a.1 ∧ minor w.2 a.2.1 a.2.2 u.1 u.2 ≠ 0

theorem route_iff {w : Web K s} {u : Duo n} :
    (∃ a, s.Route K w u a) ↔ (s.flow K w).apart u.1 u.2 := by
  induction s with
  | base n =>
      exact ⟨fun h => h.choose_spec,fun h => ⟨(),h⟩⟩
  | @step m s n ih =>
      constructor
      · rintro ⟨a,path,h⟩
        exact ⟨a.2.1,a.2.2,(ih (w := w.1) (u := a.2)).mp ⟨a.1,path⟩,h⟩
      · rintro ⟨i,j,link,h⟩
        obtain ⟨a,path⟩ := (ih (w := w.1) (u := (i,j))).mpr link
        exact ⟨(a,i,j),path,h⟩

def without (l : Flags n) (u : Duo n) (i : Fin n) :=
  l i && decide (i ≠ u.1) && decide (i ≠ u.2)

def strip (K : Type) [Field K] :
    {n : ℕ} → (s : Shape n) → Web K s → Duo n → s.Path → Web K s
  | _,.base _,l,u,_ => without l u
  | _,.step s _,w,u,a => (s.strip K w.1 a.2 a.1,reduce w.2 a.2.1 a.2.2 u.1 u.2)

theorem route_survives {w : Web K s} {u : Duo n} {a : s.Path}
    (h : s.Route K w u a) :
    Survives (s.flow K w) (s.flow K (s.strip K w u a)) u.1 u.2 := by
  induction s with
  | base n =>
    have e : (fun i => without w u i = true) =
        Survives.remove (fun i => w i = true) u.1 u.2 := by
      funext i
      simp [without,Survives.remove,and_assoc]
    rw [strip,flow,flow,e]
    exact Survives.start h
  | @step m s n ih =>
    exact (ih (w := w.1) (u := a.2) (a := a.1) h.1).step h.2

end Shape

namespace Deck
variable {K : Type} [Field K] {n k : ℕ} {s : Shape n} {d : Deck K k s}

def web : {n : ℕ} → {s : Shape n} → Deck K k s → Web K s
  | _,_,.base a => a
  | _,_,.step d b _ _ => (d.web,Buffer.value b)

theorem reach_eq (d : Deck K k s) : d.reach = s.flow K d.web := by
  induction d with
  | base _ => rfl
  | step d b t l ih => rw [reach,ih]; rfl

theorem Chosen.route {c : s.Labels} {u : Duo n} {a : s.Path} (h : d.Chosen c u a) :
    s.Route K d.web u a := by
  induction d with
  | base l => exact h
  | @step m n s d b t l ih => exact ⟨ih h.1,h.2.independent⟩

end Deck
end FastLDMI.Blocking.Root
