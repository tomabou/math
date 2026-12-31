import Rank2.Forest.BfsSlots

/-! Gather the first available inherited records at the new roots. The
single additional bit says whether every site still belongs to the old
tree of the new root, in which case we must retain that entire tree. -/
set_option autoImplicit false
namespace Rank2.Forest.Bfs
open Graph
variable {m d : ℕ}

structure Advice (m : ℕ) where
  keep : Bool
  locked : Pointer m
  outer : Pointer m
  deriving DecidableEq

abbrev Ledger (m : ℕ) := Fin m → Advice m
abbrev Labels (m : ℕ) := Fin m → Ticket m

def stay (z : Sheet m) (f : Labels m) (v : Fin m) :=
  (z v).live && decide ((z v).home = (z (f v).root).home)

def out (z : Sheet m) (f : Labels m) (v : Fin m) :=
  (z v).offered && decide ((f (z v).b).root ≠ (f v).root)

def blank (m : ℕ) : Ledger m :=
  fun v => ⟨true,(false,v),(false,v)⟩

def gatherAt (z : Sheet m) (f : Labels m) (v : Fin m) (L : Ledger m) : Ledger m :=
  let r := (f v).root
  let a := L r
  Function.update L r ⟨a.keep && stay z f v,
    if (z v).locked then (true,v) else a.locked,
    if out z f v then (true,v) else a.outer⟩

def gather (z : Sheet m) (f : Labels m) : Ledger m :=
  (List.finRange m).foldr (gatherAt z f) (blank m)

def present (f : Labels m) (r : Fin m) (p : Fin m → Bool)
    (l : List (Fin m)) (v : Fin m) :=
  v ∈ l ∧ (f v).root = r ∧ p v = true

structure Found (f : Labels m) (r : Fin m) (p : Fin m → Bool)
    (l : List (Fin m)) (a : Pointer m) : Prop where
  used : a.1 = true → present f r p l a.2
  all : ∀ v, present f r p l v → a.1 = true

variable {f : Labels m} {r v : Fin m} {p : Fin m → Bool}
    {l : List (Fin m)} {a : Pointer m} {z : Sheet m}

theorem extend {w : Fin m} (h : present f r p l w) : present f r p (v::l) w :=
  ⟨List.mem_cons_of_mem _ h.1,h.2⟩

theorem Found.remains (h : Found f r p l a) (hv : (f v).root ≠ r ∨ p v ≠ true) :
    Found f r p (v::l) a := by
  refine ⟨fun ha => extend (h.used ha),?_⟩
  rintro w ⟨hw,hr,hp⟩
  rcases List.mem_cons.mp hw with rfl|hw
  · exact (hv.elim (fun hn => hn hr) (fun hn => hn hp)).elim
  · exact h.all w ⟨hw,hr,hp⟩

theorem Found.here (h : Found f r p l a) (hv : (f v).root = r) :
    Found f r p (v::l) (if p v then (true,v) else a) := by
  by_cases he : p v = true
  · rw [ite_eq_left he]
    exact ⟨fun _ => ⟨by simp,hv,he⟩,fun _ _ => rfl⟩
  · rw [ite_eq_right he]
    exact h.remains (.inr he)

structure Recorded (z : Sheet m) (f : Labels m) (l : List (Fin m))
    (L : Ledger m) : Prop where
  locked : ∀ r, Found f r (fun v => (z v).locked) l (L r).locked
  outer : ∀ r, Found f r (out z f) l (L r).outer
  keep : ∀ r, (L r).keep = true ↔ ∀ v ∈ l, (f v).root = r → stay z f v = true

theorem recorded (z : Sheet m) (f : Labels m) (l : List (Fin m)) :
    Recorded z f l (l.foldr (gatherAt z f) (blank m)) := by
  induction l with
  | nil =>
    refine ⟨fun r => ?_,fun r => ?_,?_⟩
    · constructor <;> simp [blank,present]
    · constructor <;> simp [blank,present]
    · simp [blank]
  | cons v l ih =>
    rw [List.foldr_cons]
    refine ⟨fun r => ?_,fun r => ?_,fun r => ?_⟩
    · by_cases he : r = (f v).root
      · subst r
        rw [gatherAt,Function.update_self]
        exact (ih.locked _).here (v := v) rfl
      · rw [gatherAt,Function.update_of_ne he]
        exact (ih.locked _).remains (.inl (Ne.symm he))
    · by_cases he : r = (f v).root
      · subst r
        rw [gatherAt,Function.update_self]
        exact (ih.outer _).here (v := v) rfl
      · rw [gatherAt,Function.update_of_ne he]
        exact (ih.outer _).remains (.inl (Ne.symm he))
    · by_cases he : r = (f v).root
      · subst r
        rw [gatherAt,Function.update_self]
        simp [ih.keep,and_comm]
      · rw [gatherAt,Function.update_of_ne he]
        simp [ih.keep,Ne.symm he]

theorem gathered (z : Sheet m) (f : Labels m) :
    Recorded z f (List.finRange m) (gather z f) :=
  recorded ..


end Rank2.Forest.Bfs
