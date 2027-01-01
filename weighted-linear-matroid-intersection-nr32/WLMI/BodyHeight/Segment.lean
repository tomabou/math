import WLMI.BodyHeight.Controllers

/-!
# Local arithmetic certificates for interruptible subprograms

A segment certifies each nonlinear operation using witnesses *before*
it in the same segment. Certificates are preserved by concatenation
and taking an arbitrary prefix, including a prefix ending inside the
construction of a multiplier. Inputs at every cut point may be arbitrary.
-/
noncomputable section
namespace WLMI.BodyHeight
open History Twin WeightBits Journal
variable {n u d m : ℕ} {w : Fin n → ℚ} {l r : List Event} {e : Event}
  {X Y U Z : Type} {x : V} {a b c : Twin.Tree}

theorem Controlled.mono {S T : V → Prop} (h : Controlled S e) (g : ∀ x, S x → T x) :
    Controlled T e := by
  obtain ⟨o,v⟩ := e
  cases o <;> simp only [Controlled] at h ⊢ <;>
    first | exact trivial | exact g _ h | exact h.imp (g _) (g _)

def Segment (w : Fin n → ℚ) (u d : ℕ) (l : List Event) : Prop :=
  ∀ a e b, l = a ++ e :: b → ∀ L R : List Event, Controlled (Level w u (L ++ a ++ R) d) e

theorem Segment.cut (h : Segment w u d (l ++ r)) : Segment w u d l := by
  intro a e b eq
  rw [eq] at h
  exact h a e (b ++ r) (by rw [List.append_assoc,List.cons_append])

theorem Segment.append (h : Segment w u d l) (g : Segment w u d r) : Segment w u d (l ++ r) := by
  intro a e b eq L R
  rcases List.append_eq_append_iff.mp eq with ⟨s,rfl,h'⟩|⟨s,hl,hs⟩
  · rw [← List.append_assoc L l]
    exact g s e b h' (L++l) R
  · cases s with
    | nil =>
      rw [List.append_nil] at hl
      rw [← hl]
      simpa only [List.append_nil] using g [] e b hs.symm (L++l) R
    | cons x t =>
      rw [List.cons_append,List.cons.injEq] at hs
      rw [← hs.1] at hl
      exact h _ _ _ hl L R

theorem Segment.snoc (h : Segment w u d l)
    (g : ∀ L R : List Event, Controlled (Level w u (L ++ l ++ R) d) e) :
    Segment w u d (l ++ [e]) := by
  intro a f b eq L R
  rcases List.append_eq_append_iff.mp eq with ⟨s,rfl,h'⟩|⟨s,hl,hs⟩
  · cases s with
    | nil =>
      rw [List.append_nil]
      rw [List.nil_append,List.cons.injEq] at h'
      rw [← h'.1]
      exact g _ _
    | cons _ _ => simp at h'
  · cases s with
    | nil =>
      rw [List.append_nil] at hl
      simp only [List.nil_append,List.cons.injEq] at hs
      rw [←hl,hs.1]
      exact g _ _
    | cons x t =>
      rw [List.cons_append,List.cons.injEq] at hs
      rw [← hs.1] at hl
      exact h _ _ _ hl L R

theorem Segment.mono (h : Segment w u d l) (hd : d ≤ m) : Segment w u m l := by
  intro a e b eq L R
  exact (h _ _ _ eq L R).mono (fun _ hv => hv.mono hd)

theorem Segment.all (h : Segment w u d l) : ∀ e ∈ l, Controlled (Level w u l d) e := by
  intro e he
  obtain ⟨a,b,rfl⟩ := List.append_of_mem he
  exact h a e b rfl [] (e::b)

def Clean (w : Fin n → ℚ) (u d : ℕ) (j : Journal X) : Prop := Segment w u d j.events

theorem empty_clean (x : X) : Clean w u d (.done x) := by
  intro a e b eq
  simp [events] at eq

theorem Clean.next {j : Journal X} {f : X → Journal Y} (h : Clean w u d j)
    (g : ∀ y, Clean w u d (f y)) : Clean w u d (j.bind f) := by
  unfold Clean
  rw [events_bind]
  exact Segment.append h (g _)

theorem Clean.delay {f : Unit → Journal X} (m : ℕ) (h : Clean w u d (f ())) :
    Clean w u d (pay m f) := by
  induction m with
  | zero => exact h
  | succ _ ih => exact ih

theorem watched (j : Journal X) (m : ℕ) : ∃ r, j.events = (watch m j).events ++ r := by
  induction m generalizing j with
  | zero => cases j <;> exact ⟨_,rfl⟩
  | succ m ih =>
    cases j with
    | done => exact ⟨[],rfl⟩
    | tick e f =>
      obtain ⟨r,h⟩ := ih (f ())
      cases e with
      | none => exact ⟨_,h⟩
      | some e => exact ⟨_,congrArg (List.cons e) h⟩

theorem Clean.alarm {j : Journal X} (m : ℕ) (h : Clean w u d j) : Clean w u d (watch m j) := by
  obtain ⟨r,hr⟩ := watched j m
  unfold Clean at h
  rw [hr] at h
  exact h.cut

def Tame (w : Fin n → ℚ) (u d : ℕ) (c : Twin.Tree) : Prop :=
  ∀ x, Clean w u d (observe c x)

def Ordinary (a : Instruction) := ∀ (S : V → Prop) x, Controlled S (a,x)

theorem Tame.of_atoms (h : Atoms Ordinary c) : Tame w u d c := by
  intro x a e b he L R
  have hg := h.seen x e (by rw [he]; simp)
  exact hg _ e.2

theorem Tame.mono (h : Tame w u d c) (hd : d ≤ m) : Tame w u m c :=
  fun x => Segment.mono (h x) hd

theorem Tame.seq (ha : Tame w u d a) (hb : Tame w u d b) : Tame w u d (.seq a b) :=
  fun x => (ha x).next hb

theorem Tame.pair (ha : Tame w u d a) (hb : Tame w u d b) : Tame w u d (.pair a b) := by
  intro x
  rw [observe]
  apply (ha x).next
  intro y
  apply (hb x).next
  intro z
  exact Clean.delay _ (empty_clean _)

theorem Tame.alarm (ha : Tame w u d a) (m : ℕ) : Tame w u d (.alarm m a) := by
  intro x
  rw [observe]
  apply Clean.delay
  exact (Clean.alarm m (ha x)).next (fun _ => empty_clean _)

theorem Tame.classified {p : Setup.Compiler} {r : ℕ} {A B : Tab ℚ r n} {ξ : Tape p r n}
    (h : Tame w (width p r n) d (p.run (r,n)).1.2) : Classified p A B w ξ d :=
  Segment.all (h _)

end WLMI.BodyHeight
