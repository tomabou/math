import NR15.Tier.FoldLookup
import NR53.LevelDirectory
import NR53.UncutThin
import NR15.Run.Compile
import NR53.Magnitude
/-! Physical predicates for one directory entry and one axis. The
cleared contact fields of the cabinet are never accessed here. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Fold
open NR53 NR53.Packing NR53.Phys NR53.Phys.Bands NR53.Front Finset NR15.Run
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d f k l m b : ℕ}
  {x : Cabinet F} {i j a : Fin n}

variable {q r s : Slot x} {p : Level.Sound n x}

open NR15.Root.DNS (Stack)
abbrev Book (F : Type) := Cabinet F × Level.Index
def book (x : Cabinet F) : Book F := (Uncut.thin x,Level.directory x)
def headAt (v : Level.Index) (q : ℕ) := (v.2 q).2.2.2
def firstAt (v : Level.Index) (q : ℕ) := (v.2 q).2.1
def lastAt (v : Level.Index) (q : ℕ) := (v.2 q).2.2.1-1

def contains (x : Cabinet F) (d j i : ℕ) :=
  decide (d ≤ Level.depth x i) && decide (Level.label x i d = j)
def inHead (w : Book F) (q : ℕ) :=
  contains w.1 (firstAt w.2 q) (headAt w.2 q)
def inFoot (w : Book F) (q : ℕ) :=
  contains w.1 (lastAt w.2 q) (headAt w.2 q)

theorem thin_label (x : Cabinet F) :
    Level.label (Uncut.thin x) = Level.label x := by
  funext i d
  unfold Level.label
  split <;> rfl

theorem thin_depth (x : Cabinet F) :
    Level.depth (Uncut.thin x) = Level.depth x := rfl

theorem thin_width (x : Cabinet F) :
    Level.width (Uncut.thin x) = Level.width x := rfl

theorem thin_count (x : Cabinet F) :
    Level.count (Uncut.thin x) = Level.count x := rfl

theorem head_iff : inHead (book x) q.val i.val = true ↔ i ∈ Body p q := by
  rw [in_body]
  simp only [inHead,contains,Bool.and_eq_true,decide_eq_true_eq]
  rw [show (book x).1 = Uncut.thin x from rfl,thin_label,thin_depth]
  rfl

theorem foot_iff : inFoot (book x) q.val i.val = true ↔ i ∈ Core p q := by
  rw [in_core]
  simp only [inFoot,contains,Bool.and_eq_true,decide_eq_true_eq]
  rw [show (book x).1 = Uncut.thin x from rfl,thin_label,thin_depth]
  rfl

theorem names_iff {a : Ids} {f : ℕ → Bool} {S : Finset (Fin n)}
    (e : ∀ i : Fin n, f i.val = true ↔ i ∈ S) (u : NR53.Lists f n a) :
    Names a S := by
  have h : (range a.1).image a.2 = S.image Fin.val := by
    apply le_antisymm
    · intro j hj
      obtain ⟨i,w,rfl⟩ := mem_image.mp hj
      obtain ⟨m,l⟩ := u.valid _ (mem_range.mp w)
      exact mem_image.mpr ⟨⟨_,m⟩,(e _).mp l,rfl⟩
    · intro j hj
      obtain ⟨i,w,rfl⟩ := mem_image.mp hj
      obtain ⟨j,m,l⟩ := u.all _ i.isLt ((e _).mpr w)
      exact mem_image.mpr ⟨j,mem_range.mpr m,l⟩
  refine ⟨h,?_⟩
  rw [← h,card_image_iff.mpr ?_,card_range]
  exact fun i m j l => u.inject _ (mem_range.mp m) _ (mem_range.mp l)

theorem listed {f : ℕ → Bool} {S : Finset (Fin n)}
    (p : Level.Sound n x) (e : ∀ i : Fin n, f i.val = true ↔ i ∈ S) :
    Names (NR53.enumerate f (Level.width x)) S := by
  rw [p.dim]
  exact names_iff e (enumerate_spec _ _)

theorem Names.card {s : Ids} {S : Finset (Fin n)} (u : Names s S) : s.1 = #S :=
  u.2.trans (card_image_of_injective _ Fin.val_injective)

def scale (w : Book F) (q : ℕ) :=
  (NR53.enumerate (inHead w q) (Level.width w.1)).1 - 2
def levels (w : Book F) : Mem ℕ :=
  tab 0 w.2.1 (fun i => logFactor (scale w i))

theorem scale_eq (p : Level.Sound n x) (q : Slot x) :
    scale (book x) q.val + 2 = #(Body p q) := by
  have m : 1 < #(Body p q) := by
    obtain ⟨i,j,h,l,_,_,e⟩ := wide (p:=p) (q:=q) le_rfl (depth p q)
    exact one_lt_card.mpr ⟨i,in_body.mpr h,j,in_body.mpr l,e⟩
  rw [scale,show Level.width (book x).1 = Level.width x from rfl,(listed p (fun i => head_iff (p:=p) (q:=q) (i:=i))).card]
  omega

theorem levels_eq (p : Level.Sound n x) (q : Slot x) :
    levels (book x) q.val = lev p q := by
  rw [levels,tab_in _ _ (show q.val < (book x).2.1 from q.isLt),logFactor,scale_eq p]
  rfl

theorem thin_data (x : Cabinet F) :
    Level.directory (Uncut.thin x) = Level.directory x ∧
    Level.rate (Uncut.thin x) = Level.rate x := by
  have a : Level.apart (Uncut.thin x) = Level.apart x := by
    funext i j d
    simp only [Level.apart,thin_depth,thin_label]
    rfl
  have g : Level.big (Uncut.thin x) = Level.big x := by
    funext i d
    simp only [Level.big,Level.members,thin_depth,thin_width,a]
    rfl
  have f : Level.firstOf (Uncut.thin x) = Level.firstOf x := by
    funext i
    have o : Level.sole (Uncut.thin x) = Level.sole x := by
      funext i d
      simp only [Level.sole,a]
    simp only [Level.firstOf,o,thin_depth]
  have e : Level.leave (Uncut.thin x) = Level.leave x := by
    funext i d l
    simp only [Level.leave,Level.dropped,thin_label,thin_count,g,a]
  have w : Level.walk (Uncut.thin x) = Level.walk x := by
    funext s
    simp only [Level.walk,Level.startAt,Level.record,Level.exitAt,thin_label,thin_count,
      thin_depth,f,e,g]
    rfl
  constructor
  · simp only [Level.directory,Level.trace,Level.capacity,w,thin_count]
  · rfl

end NR15.Tier.Fold
