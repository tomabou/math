import GMP.Panels.Decoder.Compress
import GMP.Panels.DecodeUnique
import GMP.Panels.DecodeOutput
import GMP.Refresh.Board
import GMP.Trail

namespace GMP.Panels.Decoder

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open UMP.HI Finset
open scoped Classical

variable {n m p k i : ℕ} {G : GMP.Instance (Fin n) (Fin m)} {s : UMP.Selection m}
    {t : State (Node n m) Bit} {a : Frozen.Archive}
    {h : FrozenChart G s t k a} {x y : Node n m}
    {Q R : UMP.Selection m} {X : Array ℕ} {Y : Array Bit}
    {L : Trail.Library} {rows : Array Tree.Row} {points : Tour.Points}
    {rot rank : ℕ → ℕ}


/-- Arbitrary order, no duplicate pair IDs. -/
def Recorded (R : UMP.Selection m) (X : Array ℕ) :=
  X.toList.Nodup ∧ ∀ j : ℕ, j ∈ X.toList ↔ ∃ k ∈ R, k.val = j

/-- The output coordinates are interleaved in the order of the selected pairs. -/
def Beta (h : FrozenChart G s t k a) (i : ℕ) (Q : UMP.Selection m)
    (X : Array ℕ) (Y : Array Bit) :=
  Y.size = 2*X.size ∧ ∀ j : Fin X.size, ∀ k : Fin m, X[j.val]? = some k.val →
    ∀ b : Bool, Y[2*j.val+b.toNat]? = some (h.beta i Q (.inl (k,b)))

abbrev Data := (Array Tree.Row × Tour.Points) × Trail.Library × Array ℕ

structure Schedule (p : ℕ) (R : UMP.Selection m) where
  id : Fin p → Fin m
  inj : Function.Injective id
  all : ∀ b, b ∈ R ↔ ∃ j, id j = b

theorem Recorded.schedule (record : Recorded R X) :
    ∃ E : Schedule X.size R, Encodes X (Fin.val ∘ E.id) := by
  have mem (i : Fin X.size) := (record.2 X[i.val]).mp (by simp)
  choose f good eq using mem
  have inj : Function.Injective f := by
    intro i j h
    have lit : X[i.val] = X[j.val] := (eq i).symm.trans ((congrArg Fin.val h).trans (eq j))
    have same : (⟨i.val,by simp⟩ : Fin X.toList.length) = ⟨j.val,by simp⟩ := by
      rw [← record.1.get_inj_iff]
      simpa using lit
    exact Fin.ext (congrArg Fin.val same)
  have all (b) : b ∈ R ↔ ∃ j, f j = b := by
    constructor
    · intro m
      obtain ⟨j,hj,v⟩ := List.mem_iff_getElem.mp ((record.2 b.val).mpr ⟨b,m,rfl⟩)
      let k : Fin X.size := ⟨j,by simpa using hj⟩
      exact ⟨k,Fin.ext ((eq k).trans (by simpa [k] using v))⟩
    rintro ⟨j,rfl⟩
    exact good j
  refine ⟨⟨f,inj,all⟩,rfl,?_⟩
  intro j
  exact (Array.getElem?_eq_getElem j.isLt).trans (congrArg some (eq j).symm)

end GMP.Panels.Decoder
