import FastLDMI.Core.Physical
import LDMI.Reindex

/-!
# A fixed bank of spare pairs for uncolored shortest augmentation

Terminal and input pair indices retain their types. The extra summand
is a bank of currently unused pairs, consumed monotonically by blossoms.
No entries of an unused pair are part of a selected principal minor.
-/
namespace FastLDMI.HI
open LDMI Finset Sum

abbrev V (T I R : Type) := Axes T (I ⊕ R)
variable {T I R K : Type}

def root (a : T) : V T I R := inl a
def fst (i : I) : V T I R := inr (inl (inl i))
def snd (i : I) : V T I R := inr (inr (inl i))
def bud (j : R) : V T I R := inr (inl (inr j))
def tip (j : R) : V T I R := inr (inr (inr j))

@[simp] theorem bud_ne_tip (a b : R) :
    bud (T := T) (I := I) a ≠ tip b := by simp [bud,tip]

def slots (t : Finset T) (d : Finset I) (a : Finset R) : Finset (V T I R) :=
  axes t (d.disjSum a)

variable {t : Finset T} {d : Finset I} {a : Finset R}

@[simp] theorem mem_root {u : T} : root u ∈ slots t d a ↔ u ∈ t := by simp [root,slots]
@[simp] theorem mem_fst {i : I} : fst i ∈ slots t d a ↔ i ∈ d := by simp [fst,slots]
@[simp] theorem mem_snd {i : I} : snd i ∈ slots t d a ↔ i ∈ d := by simp [snd,slots]
@[simp] theorem mem_bud {j : R} : bud j ∈ slots t d a ↔ j ∈ a := by simp [bud,slots]
@[simp] theorem mem_tip {j : R} : tip j ∈ slots t d a ↔ j ∈ a := by simp [tip,slots]

theorem slots_card (t : Finset T) (d : Finset I) (a : Finset R) :
    (slots t d a).card = t.card + 2*d.card + 2*a.card := by
  rw [slots,axes_card,card_disjSum]
  omega

theorem slots_mono {t' : Finset T} {d' : Finset I} {a' : Finset R}
    (u : t ⊆ t') (v : d ⊆ d') (w : a ⊆ a') : slots t d a ⊆ slots t' d' a' :=
  axes_subset.mpr ⟨u,disjSum_mono v w⟩

theorem slots_insert [DecidableEq T] [DecidableEq I] [DecidableEq R]
    (t : Finset T) (d : Finset I) (a : Finset R) (j : R) :
    slots t d (insert j a) = insert (bud j) (insert (tip j) (slots t d a)) := by
  ext v
  rcases v with _|((_|_)|(_|_)) <;> simp [slots,bud,tip]

def embed : Axes T I → V T I R := Sum.map id (Sum.map inl inl)
def forget : V T I R → Option (Axes T I)
  | .inl u => some (.inl u)
  | .inr (.inl (.inl i)) => some (.inr (.inl i))
  | .inr (.inr (.inl i)) => some (.inr (.inr i))
  | _ => none

@[simp] theorem forget_embed (v : Axes T I) :
    forget (R := R) (embed v) = some v := by rcases v with _|(_|_) <;> rfl

theorem embed_injective : Function.Injective (embed (T := T) (I := I) (R := R)) :=
  fun i j e => Option.some.inj (by simpa only [forget_embed] using congrArg forget e)

theorem slots_empty [DecidableEq T] [DecidableEq I] [DecidableEq R]
    (t : Finset T) (d : Finset I) :
    slots t d (∅ : Finset R) = (axes t d).image embed := by
  ext v
  rw [mem_image]
  constructor
  · rcases v with u|((i|j)|(i|j))
    · exact fun h => ⟨inl u,mem_terminal.mpr (mem_root.mp h),rfl⟩
    · exact fun h => ⟨inr (inl i),mem_first.mpr (mem_fst.mp h),rfl⟩
    · simp [slots]
    · exact fun h => ⟨inr (inr i),mem_second.mpr (mem_snd.mp h),rfl⟩
    · simp [slots]
  · rintro ⟨u|(_|_),h,rfl⟩ <;> simpa [embed,slots] using h

variable [Field K]

def initializeTable (A : Mat (Axes T I) K) (x y : V T I R) : K :=
  match forget x, forget y with
  | some i, some j => A i j
  | _, _ => 0

theorem alt_init {A : Mat (Axes T I) K} (h : Alt A) :
    Alt (initializeTable (R := R) A) := by
  constructor
  · intro i
    unfold initializeTable
    cases forget i <;> simp [h.diag]
  · intro i j
    unfold initializeTable
    cases forget i <;> cases forget j <;> first | exact h.skew _ _ | simp

variable [Fintype T] [Fintype I] [Fintype R]

/-- All physical minors are recovered by adjoining exactly the activated
auxiliary pairs. This is preserved by every update, independently of which
terminal or real-pair choices may later be requested. -/
structure Same (A : Mat (Axes T I) K) (B : Mat (V T I R) K) (used : Finset R) : Prop where
  alt : Alt B
  reg : ∀ t d, Reg B (slots t d used) ↔ Reg A (axes t d)

theorem same_init [DecidableEq T] [DecidableEq I] [DecidableEq R]
    {A : Mat (Axes T I) K} (h : Alt A) :
    Same A (initializeTable A) (∅ : Finset R) := by
  refine ⟨alt_init h,fun s d => ?_⟩
  rw [slots_empty]
  apply reg_image embed_injective
  intro i _ j _
  simp [initializeTable]

end FastLDMI.HI
