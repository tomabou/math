import NR53.BundleListCore
import NR53.BundleListPaid
import NR53.SilentHeadPrune

/-! Filtering commutes with extension by a block, including a hit that had already been inserted. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve.Bundle
section
open Finset Front
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {i j k n m : ℕ} {x : I → X} {d e : Ids} {b : Index} {q : Mem Bool}
  {s t : Shelf} {y z : Sides} {B : I → Index} {D : I → Ids} {S : I → Shelf}
  {v : Mem ℕ} {a : Data F} {u : Bool}

theorem gather_push (q : Mem Bool) (s : Shelf) (d : Ids) (i : ℕ) :
    gather q s (pushId i d) =
      if q i then enter (gather q s d) i else gather q s d :=
  NR53.Tape.fold_push (fun p j => if q j then enter p j else p) s d i

theorem gather_enter (q : Mem Bool) (h : Exact s) (i : ℕ) :
    gather q blank (enter s i).1 =
      if q i then enter (gather q blank s.1) i else gather q blank s.1 := by
  by_cases t : s.2 i = true
  · rw [enter,ite_eq_left t]
    split
    next a =>
      have b := ((gather_spec q blank_exact s.1).1.2 i).mpr
        ((clear_gather ..).mpr ⟨(h.2 _).mp t,a⟩)
      rw [enter,ite_eq_left b]
    rfl
  rw [enter,ite_eq_right t]
  exact gather_push q blank s.1 i

theorem gather_full (h : Exact s) (e : ∀ i, occurs d i → q i = u) :
    gather q blank (full s d).1 =
      if u then full (gather q blank s.1) d else gather q blank s.1 := by
  rcases d with ⟨n,v⟩
  induction n with
  | zero => cases u <;> rfl
  | succ n ih =>
    have l := ih (by rintro _ ⟨j,t,p⟩;exact e _ ⟨j,Nat.lt_succ_of_lt t,p⟩)
    change gather q blank (enter (full s (n,v)) (v n)).1 = _
    rw [gather_enter _ (full_exact h _),l,e _ ⟨n,lt_add_one _,rfl⟩]
    cases u <;> rfl

theorem gather_next (h : Simple (n+1,v)) (q : Mem Bool) :
    (gather q blank (n+1,v)).1 =
    if q (v n) then pushId (v n) (gather q blank (n,v)).1 else (gather q blank (n,v)).1 := by
  let s := gather q blank (n,v)
  have a : s.2 (v n) ≠ true := fun t =>
    h.fresh ((clear_gather ..).mp (((gather_spec q blank_exact (n,v)).1.2 _).mp t)).1
  change (if q (v n) then enter s (v n) else s).1 = _
  rw [enter,ite_eq_right a]
  split <;> rfl

/-! A single test per representative returns the exact same expanded shelf, including element order and all membership flags. -/
def Uniform (b : Index) (q : Mem Bool) :=
  ∀ i j, hit (b i) j → q j = q i

theorem expand_push (b : Index) (d : Ids) (i : ℕ) :
    expand b (pushId i d) = full (expand b d) (b i).1 :=
  NR53.Tape.fold_push (fun s j => full s (b j).1) blank d i

theorem filter_expand (a : Simple d) (r : Uniform b q) :
    gather q blank (expand b d).1 = expand b (gather q blank d).1 := by
  rcases d with ⟨n,v⟩
  induction n with
  | zero => rfl
  | succ n ih =>
    change gather q blank (full (expand b (n,v)) (b (v n)).1).1 = _
    rw [gather_full (expand_exact ..) (u:=q (v n)) (fun _ => r _ _),
      ih a.prev,gather_next a]
    split
    · rw [expand_push]
    rfl

theorem filter_kept (a : Simple d) (r : Uniform b q) (l : ∀ i, occurs d i → q i = true) :
    gather q blank (expand b d).1 = expand b d := by
  rcases d with ⟨n,v⟩
  induction n with
  | zero => rfl
  | succ n ih =>
    have y := ih a.prev (by rintro _ ⟨j,t,p⟩;exact l _ ⟨j,Nat.lt_succ_of_lt t,p⟩)
    change gather q blank (full (expand b (n,v)) (b (v n)).1).1 = _
    rw [gather_full (expand_exact ..) (u:=q (v n)) (fun _ => r _ _),
      y,ite_eq_left (l _ ⟨n,lt_add_one _,rfl⟩)]
    rfl

theorem filter_again (a : Simple d) (r : Uniform b q) :
    gather q blank (expand b (gather q blank d).1).1 = gather q blank (expand b d).1 := by
  rw [filter_expand a r]
  exact filter_kept (gather_spec q blank_exact d).1.1 r (fun _ h => ((clear_gather ..).mp h).2)

end

/-! Two indices of blocks, one per side. The physical shelf has one entry per represented child. -/
section
open NR53.Reserve.Splice
open Front Panel Scope OrderTree
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m i j k : ℕ}
variable {x : I → X} {B : I → Data F} {N K J ℓ : I → ℕ}
  {V : I → Plate F} {D : I → Ids} {Q : I → Index} {Y : I → Stick F}
variable {S : I → Strip F}
open NR53.Front.Look
variable {E : I → Keys} {R : I → Reserve.Dir} {A : I → Mem ℕ} {P : I → ℕ}
variable {U : I → Tablet F}
variable {L : I → Union.Links} {A₀ : I → Bool}
variable {a : Data F} {p p' : Tablet F} {q : Index} {t : ℕ}
  {d₀ d₁ : Ids} {D' : I → Ids} {U' : I → Tablet F} {L₀ : I → ℕ}
variable {r : Tablet F} {bit : Bool} {W : I → Tablet F}
variable {z : Agenda} {u : Inbox} {s : Sides} {g : OrderTree.Log.Book}

section
variable {h : Settings F} {f f' : LineUp F} {ℓ₀ : ℕ} {τ : ℝ}
variable {M : I → Settings F} {E₁ E₂ : I → LineUp F} {R₁ R₂ : I → ℕ}
variable {f'' : LineUp F} {l c e m₀ : ℕ} {L₁ : I → ℕ}
variable {j₁ i₁ t₁ : X → ℕ} {p₁ : X → Pane F}
variable {D₀ : I → ShiftSource F}
variable {Y₀ Y₁ : Mem Bool} {o : Office F} {g₀ : Bins} {d : Ids} {u₀ u₁ : Agenda}
variable {C : I → Reserve.Config F} {Z : I → Pause F} {b₀ : X → Mem ℕ} {g₁ : X → OrderTree.Log.Book}
variable {ρ₀ ρ₁ : Bool} {k' t' : ℕ} {y₀ y₁ : LineUp F}

abbrev Directory := Index × Index

def choose (b : Directory) (v : Bool) := if v then b.1 else b.2

def Together (a : Data F) (b : Directory) :=
  ∀ (v : Bool) i j, hit (choose b v i) j → a.2.1 j = a.2.1 i

def Organized (b : Directory) (s : Sides) :=
  ∀ v, Separated (choose b v) (sideAt s v).1

def contents (b : Directory) (s : Sides) : Sides :=
  (expand b.1 s.1.1,expand b.2 s.2.1)

def presented (f : LineUp F) (s : Sides) : LineUp F := (f.1,f.2.1,f.2.2.1,s)
def virtual (b : Directory) (f : LineUp F) := presented f (contents b f.2.2.2)

variable {b : Directory}

theorem contents_side (b : Directory) (s : Sides) (v : Bool) :
    sideAt (contents b s) v = expand (choose b v) (sideAt s v).1 := by cases v <;> rfl

theorem contents_update (b : Directory) (s : Sides) (v : Bool) (d : Shelf) :
    contents b (putSide s v d) = putSide (contents b s) v (expand (choose b v) d.1) := by
  cases v <;> rfl

theorem organized_update (m : Organized b s) (v : Bool) (q : Mem Bool) :
    Organized b (putSide s v (gather q blank (sideAt s v).1)) := by
  intro y
  by_cases t : y = v
  · subst y
    rw [side_here]
    exact (m v).trim q
  rw [side_there _ _ _ _ t]
  exact m y

theorem Together.tests (a₀ : Together a b) (v : Bool) (f : LineUp F) (k : ℕ) :
    Uniform (choose b v) (dormant (tableOf a f) k) := by
  intro i j l
  change decide ((header a (asOffice a f.1.1).2 k j).2.1 = 0) =
    decide ((header a (asOffice a f.1.1).2 k i).2.1 = 0)
  rw [header,header,keyAt,keyAt,a₀ v i j l]

end

/-! The first pass obtains the surviving representatives. Only an acceptance invokes a second pass with the expanded survivors. -/
section
variable {h : Splice.Settings F} {f f' : LineUp F} {ℓ₀ : ℕ} {τ : ℝ}
variable {M : I → Splice.Settings F} {E₁ E₂ : I → LineUp F} {R₁ R₂ : I → ℕ}
variable {f'' : LineUp F} {l c e m₀ : ℕ} {L₁ : I → ℕ}
variable {j₁ i₁ t₁ : X → ℕ} {p₁ : X → Pane F}
variable {D₀ : I → ShiftSource F}
variable {Y₀ Y₁ : Mem Bool} {o : Office F} {g₀ : Bins} {d : Ids} {u₀ u₁ : Agenda}
variable {C : I → Reserve.Config F} {Z : I → Pause F} {b₀ : X → Mem ℕ} {g₁ : X → OrderTree.Log.Book}
variable {ρ₀ ρ₁ : Bool} {k' t' : ℕ} {y₀ y₁ : LineUp F}

def emit (a : Data F) (h : Splice.Settings F) (f : LineUp F) :=
  !(decide (f.2.1.1.1 = 0)) && Splice.ready a h f

def other (h : Splice.Settings F) (f : LineUp F) := across h.1.2 (keyOf f)

def part (h : Splice.Settings F) (f f' : LineUp F) := (sideAt f'.2.2.2 (other h f)).1

def replay (b : Directory) (h : Splice.Settings F) (f f' : LineUp F) :=
  putSide emptySides (other h f) (expand (choose b (other h f)) (part h f f'))

def preview (a : Data F) (b : Directory) (h : Splice.Settings F) (f f' : LineUp F) :=
  if emit a h f then replay b h f f' else emptySides

def work (a : Data F) (b : Directory) (h : Splice.Settings F) (f f' : LineUp F) :=
  if emit a h f then listCost (choose b (other h f)) (part h f f') else 0

def Step (a : Data F) (b : Directory) (h : Splice.Settings F)
    (f f' : LineUp F) (t j : ℕ) :=
  ∃ y z l m, Hop a h f y l j ∧
    Hop a h (presented f (preview a b h f y)) z m j ∧
    f' = presented z y.2.2.2 ∧ l ≤ t ∧ m ≤ t ∧ work a b h f y ≤ t

def listing (β : ℕ) (s : Sides) := sideLen s * (β+1)

def Saves (b : Directory) (β : ℕ) (s u : Sides) (t k : ℕ) :=
  t + listing β u + 2*listing β (contents b s) ≤
    2*(k + listing β (contents b u)) + listing β s

variable {b : Directory}

theorem Step.busy (r : Step a b h f f' t j) : checking f = true := by
  obtain ⟨_,_,_,_,m,_⟩ := r
  exact m.busy

theorem Step.height (r : Step a b h f f' t j) : lineHeight f' = lineHeight f := by
  obtain ⟨_,_,_,_,_,m,rfl,_⟩ := r
  exact m.height

theorem Step.shrinks (r : Step a b h f f' t j) : Head.Filtered f.2.2.2 f'.2.2.2 := by
  obtain ⟨_,_,_,_,m,_,rfl,_⟩ := r
  have l := Head.hop_filtered m
  exact l

end

end

end NR53.Reserve.Bundle
