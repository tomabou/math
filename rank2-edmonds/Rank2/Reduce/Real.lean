import Rank2.Reduce.Match
import Rank2.Union.Sequence

/-! No nonzero equation can join an occupied slot to an empty one. -/

set_option autoImplicit false
noncomputable section
namespace Rank2.Local
open Matrix Transfer Pencil Reach Run Polynomial
open Internal (Supported Mid)
variable {m d w : ℕ} {K I J : Type} [Field K]
variable {F : Type} [Field F] {A : Matrix I (Line m) K} {B : Mid m K} {D : Matrix (Line m) J K}
    {x y : Fin m → K} {P Q S U : Finset (Fin m)} {i j : Fin m}
    {v u a b : Line m → K} {e r : Line m} {c : K} {n k p q : ℕ}
local notation "T" => Line m

namespace Layout
variable {s t : Layout m q} {l o : Fin q} {z : Fin q → K} {α β : Fin 2}

variable {H : Flat q K} {r' : Line q}

structure Reported (s : Layout m q) (B : Mid m K) (D : Matrix T J K) (H : Flat q K) : Prop where
  valid : H.Valid
  exact : ∀ v, H.In v ↔ Quiet (s.core B) (s.right D) v

theorem vacant_row (hv : s.slot r'.1 = none) (B : Mid m K) (D : Matrix T J K) :
    Quiet (s.core B) (s.right D) (Pi.single r' 1) := by
  apply single_silent
  intro j
  rw [genR,inR,core_map,right_map]
  have hr := good (s.core B)
  rw [core_map] at hr
  rw [← movedR (of_regular hr)]
  exact right_void hv _ _

theorem Reported.lonely (h : Reported s B D H) (hv : s.slot r'.1 = none) :
    H.root r' = r' ∧ H.wt r' = 1 := by
  have he := (h.exact _).mpr (vacant_row hv B D) r'
  rw [Pi.single_eq_same] at he
  by_cases hh : H.root r' = r'
  · exact ⟨hh,by simpa [hh] using he.symm⟩
  · rw [Pi.single_eq_of_ne hh,mul_zero] at he
    exact (one_ne_zero he).elim

def Pin (s : Layout m q) := {r : Line m // r.1 ∈ s.area}

instance (s : Layout m q) : Fintype s.Pin := inferInstanceAs (Fintype {r : T // r.1 ∈ s.area})

def index (s : Layout m q) (a : s.Pin) : Line q := ((mem.mp a.property).choose,a.val.2)

theorem index_eq (s : Layout m q) (a : s.Pin) :
    s.slot (s.index a).1 = some a.val.1 := (mem.mp a.property).choose_spec

theorem slice_index (s : Layout m q) (v : T → K) (a : s.Pin) :
    s.slice v (s.index a) = v a.val := by
  simp only [slice,s.index_eq]
  rfl

theorem injective (s : Layout m q) : Function.Injective s.index := by
  intro a b he
  have h := s.index_eq a
  rw [he,s.index_eq] at h
  exact Subtype.ext (Prod.ext (Option.some.inj h.symm) (congrArg (fun r : Line q => r.2) he))

theorem count (s : Layout m q) : Fintype.card s.Pin ≤ 2*q := by
  have he := Fintype.card_le_of_injective _ s.injective
  simpa [Line,mul_comm] using he

theorem pin_of_real (hi : s.slot r'.1 = some i) : ∃ a, s.index a = r' := by
  let a : s.Pin := ⟨(i,r'.2),mem.mpr ⟨_,hi⟩⟩
  exact ⟨a,Prod.ext (s.unique (s.index_eq a) hi) rfl⟩

theorem Reported.pin_root (h : Reported s B D H) (a : s.Pin) (ha : s.index a ∈ H.live) :
    ∃ b, s.index b = H.root (s.index a) := by
  cases he : s.slot (H.root (s.index a)).1 with
  | some i => exact pin_of_real he
  | none =>
    have hh := (h.exact _).mpr (vacant_row he B D) (s.index a)
    have hn : s.index a ≠ H.root (s.index a) := by
      intro hn; rw [← hn,s.index_eq] at he; contradiction
    rw [Pi.single_eq_of_ne hn,Pi.single_eq_same,mul_one] at hh
    exact ((h.valid.nz _).mpr ha hh.symm).elim

end Layout
end Rank2.Local
