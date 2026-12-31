import NR53.ArchiveCatalogue
import NR53.ArchiveVolume
import NR53.DelayInstall

/-! The two bisections only inspect valid indices in their respective rows. The branch at the end sentinel ignores all out-of-row values. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Archive
open Finset
variable {F X Y : Type} [Field F] {I : Type*} {T : I → ℝ}
variable {i j k l m n t u b r σ : ℕ}
variable [DecidableEq F]
variable {q : Times} {d : Deltas F} {c e : Region}
  {q₀ : Times} {d₀ : Deltas F} {z : Mem (Data F)} {g : Pile F}
variable {a a' : Rows F} {p : Path F} {v : Entry F} {g₀ g' : Pile F}
  {z' : Mem (Data F)} {θ θ' : Bool}
variable {G G' Z Z' G₀ : Mem (Pile F)} {r₀ : Mem Bool}
variable {w : Plan F} {s : Book F} {r₁ : Mem Bool}

section
variable {x y : Cabinet F}

theorem offset_part {a p : Segments X} (u : Sees c a p) (h : Sorted p l) (k : ℕ) :
    part (offset c a) k = part p k := by
  have e : (offset c a).1 = p.1 := u.2.1
  have b := h.split k
  have r : locate (offset c a) k = locate p k := by
    apply Split.exact
    refine ⟨b.bound.trans_eq e.symm,?_,?_⟩
    · intro i m
      simp only [beyond,offset,u.2.2 _ (m.trans_le b.bound)]
      exact b.before i m
    intro i m w
    simp only [beyond,offset,u.2.2 _ (w.trans_eq e)]
    exact b.after i m (w.trans_eq e)
  rw [part,r,part,atPart,atPart]
  by_cases y : locate p k < p.1
  · simp only [offset,u.2.1,u.2.2 _ y]
  simp only [e,y,false_and,ite_false]

theorem Sees.position {p a : File X} (u : Sees c a p) (r : i < p.1) : c.1+i < a.1 :=
  (Nat.add_lt_add_left (r.trans_eq u.2.1.symm) _).trans_le u.1

end

/-! Flat scalar backing for a permanent reader. The old frames and the newer packets share one array of opaque data handles. -/
section
open Phys.Uncut
variable {x y : Cabinet F}

abbrev Label := (ℕ × ℕ) × Region × Region
abbrev Board (F : Type) := (ℕ × ℕ) × Rows F × Path F × Mem (Slot F) × Mem Label
abbrev Bases (F : Type) := Group (FrameAt F)
abbrev Paths (F : Type) := Group (ℕ × ℕ × Entry F)

def missing (F : Type) [Field F] := (blankPile F).2.2 0
def unused (F : Type) [Field F] : Data F := (missing F).2.2.2.1
def save (v : FrameAt F) (j : ℕ) : Slot F := (v.1,v.2.1,v.2.2.1,j,v.2.2.2.2)
def clear (F : Type) [Field F] (j : ℕ) : Slot F := (0,0,0,j,0,0,0)
def emptyLabel : Label := ((0,0),(0,0),(0,0))

def paths (n : ℕ) (s : Book F) : Paths F := joinRows (noPath F) s.2.2 n

def total (n σ : ℕ) (s : Book F) (b : Bases F) (p : Paths F) :=
  n + σ + size s + b.1.1 + p.1.1

def labels (n : ℕ) (b : Bases F) (p : Paths F) (Z : Mem (Pile F)) :=
  tab emptyLabel n (fun i => (((Z i).1,(Z i).2.1),p.2 i,b.2 i))
def savedBase (σ : ℕ) (b : Bases F) :=
  tab (clear F 0) b.1.1 (fun i => save (b.1.2 i) (σ+i))
def handles (σ : ℕ) (z : Mem (Data F)) (b : Bases F) :=
  tab (unused F) (σ+b.1.1) (fun j => if j < σ then z j else (b.1.2 (j-σ)).2.2.2.1)

def board (n σ : ℕ) (s : Book F) (b : Bases F) (p : Paths F) (Z : Mem (Pile F)) : Board F :=
  ((n,total n σ s b p),s.2.1,p.1,savedBase σ b,labels n b p Z)

def prepare (n σ : ℕ) (s : Book F) (z : Mem (Data F)) (b : Bases F)
    (p : Paths F) (Z : Mem (Pile F)) : SourceTable (Board F) (Data F) :=
  let d := total n σ s b p
  ((board n σ s b p Z,handles σ z b),unused F,d,logFactor d)

/-! The reader owns scalar records and flat arrays only. No old stack can enter the backing except through a charged copy. -/
section
variable {b : Bases F} {l₀ : Paths F} {y₀ : Board F}

def pairSchema (F : Type) : Scope.Cell F Region := .pair (.nat 0) (.nat 0)
def sumSchema (F : Type) [Field F] : Scope.Cell F (Summary F) :=
  .pair (.nat 0) (.pair (.nat 0) (.fld 0))
def entrySchema (F : Type) [Field F] : Scope.Cell F (Entry F) :=
  .pair (.pair (.nat 0) (sumSchema F)) (.pair (.nat 0) (.pair (pairSchema F) (pairSchema F)))
def slotSchema (F : Type) [Field F] : Scope.Cell F (Slot F) :=
  .pair (.nat 0) (.pair (.nat 0) (.pair (.fld 0) (.pair (.nat 0) (sumSchema F))))

def schema (F : Type) [Field F] : Scope.Seal F (Board F) :=
  .pair (.one (pairSchema F))
    (.pair (.pair (.pair (.one (.nat 0)) (.vec (pairSchema F)))
      (.pair (.one (.nat 0)) (.vec (.pair (.nat 0) (.pair (.fld 0) (.fld 0))))))
      (.pair (.pair (.one (.nat 0)) (.vec (.pair (.nat 0) (.pair (.nat 0) (entrySchema F)))))
        (.pair (.vec (slotSchema F))
          (.vec (.pair (pairSchema F) (.pair (pairSchema F) (pairSchema F)))))))

def sealedBoard (n σ : ℕ) (s : Book F) (b : Bases F) (p : Paths F) (Z : Mem (Pile F)) :=
  (schema F).copy (total n σ s b p) (board n σ s b p Z)

theorem seal_rows (n σ : ℕ) (s : Book F) (b : Bases F) (p : Paths F) (Z : Mem (Pile F)) :
    Later s.2.1 (sealedBoard n σ s b p Z).2.1 := by
  constructor
  · refine ⟨le_rfl,fun i r => ?_⟩
    exact ite_eq_left (show i < total n σ s b p by unfold total size;omega)
  · refine ⟨le_rfl,fun i r => ?_⟩
    exact ite_eq_left (show i < total n σ s b p by unfold total size;omega)

theorem seal_paths (n σ : ℕ) (s : Book F) (b : Bases F) (p : Paths F) (Z : Mem (Pile F)) :
    before p.1 (sealedBoard n σ s b p Z).2.2.1 := by
  refine ⟨le_rfl,fun i r => ?_⟩
  exact ite_eq_left (show i < total n σ s b p by unfold total;omega)

/-! Look up a segment before falling back to the original live prefix. A missing cell uses the designated end of the reference array. -/
def label (y : Board F) (i : ℕ) := y.2.2.2.2 i
def trail (y : Board F) (i : ℕ) := offset (label y i).2.1 y.2.2.1
def original (y : Board F) (i k : ℕ) : Slot F :=
  let r := (label y i).2.2
  if k < r.2 then y.2.2.2.1 (r.1+k) else clear F y.1.2

def slot (y : Board F) (i k : ℕ) : Slot F :=
  match part (trail y i) k with
  | some (v,u) => select y.2.1 i v u
  | none => original y i k

def refs (n σ : ℕ) (s : Book F) (z : Mem (Data F)) (b : Bases F)
    (p : Paths F) (Z : Mem (Pile F)) := borrow (prepare n σ s z b p Z)

theorem label_eq (n σ : ℕ) (s : Book F) (b : Bases F) (p : Paths F)
    (Z : Mem (Pile F)) (i : ℕ) :
    label (sealedBoard n σ s b p Z) i = labels n b p Z i := by
  change (if i < total n σ s b p then _ else emptyLabel) = _
  split
  · rfl
  next e =>
    rw [labels,tab,ite_eq_right (show ¬ i < n by unfold total at e;omega)]

theorem trail_eq (n σ : ℕ) (s : Book F) (b : Bases F) (Z : Mem (Pile F))
    (r : i < n) (h : Sorted (s.2.2 i) l) (k : ℕ) :
    part (trail (sealedBoard n σ s b (paths n s) Z) i) k = part (s.2.2 i) k := by
  rw [trail,label_eq,labels,tab_in _ _ r]
  exact offset_part (((joined (noPath F) s.2.2 n).2.2 i r).weaken
    (seal_paths n σ s b (paths n s) Z)) h k

/-! Old and new handles occupy disjoint prefixes. All out-of-range requests use the blank handle, including in the empty case. -/
theorem refs_new (r : j < σ) : refs n σ s z b l₀ Z j = z j := by
  change (if j < total n σ s b l₀ then handles σ z b j else _) = _
  rw [ite_eq_left (show j < total n σ s b l₀ by unfold total;omega),handles,
    tab_in _ _ (show j < σ+b.1.1 by omega),ite_eq_left r]

def Clean (n : ℕ) (G : Mem (Pile F)) :=
  ∀ i < n, ∀ j, (G i).2.1 ≤ j → (G i).2.2 j = missing F

/-! Every lookup returns the exact complete pile, including all out-of-range axes and unused storage above the current top. -/
def Unused (n : ℕ) (G : Mem (Pile F)) := ∀ i, n ≤ i → G i = blankPile F

end

end

end NR53.Front.Archive
