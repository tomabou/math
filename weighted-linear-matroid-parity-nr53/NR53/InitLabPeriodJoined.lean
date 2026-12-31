import NR53.InitLabPeriodVirtual
import NR53.PrintField

/-! Any two collections of child shelves have the same joined span when their pivots and cells agree. This construction keeps the actual empty witness. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Finset Front Phys Skew Skew.Hubs Wedge
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n D d e u r m N t k a b l : ℕ} {x y : Cabinet F} {h g z : Pile F}
  {i j : Fin n}
open Matrix Bands
open scoped Classical
variable {p s : Fin n → ℤ} {L : Set (Fin n)} {γ : Fin n → Bool}
  {b : Fin n}
open Spin Phys.Reader
variable {d : Plate F n} {P Q : FamilyOut F (Fin n)} {h h' : Fin n → Pile F}
  {parts : Fin n → FamilyOut F (Fin n)} {S : Set (Fin n)}

def joinedFamily (d : Plate F n) (L : Set (Fin n)) (parts : Fin n → FamilyOut F (Fin n)) :=
  Join parts (centers d.pin L)

def joinedStars (F : Type) [Field F] (d : Plate F n) (L : Set (Fin n)) :=
  {x | Mix (fun k => stars F k (d.cell k)) (centers d.pin L) x}

def Subtrees (d : Plate F n) (s : Fin n → ℤ) (L : Set (Fin n)) (h : Fin n → Pile F)
    (parts : Fin n → FamilyOut F (Fin n)) :=
  ∀ k ∈ centers d.pin L, Shelf s d.price h k (d.cell k) (parts k)

theorem Subtrees.real (q : Subtrees d s L h parts) (o : ∀ i, s i % 2 = 1) :
    Realizes d.price s (joinedFamily d L parts) (joinedStars F d L) := by
  have g (k) (u : k ∈ centers d.pin L) := (q _ u).real o
  refine ⟨Join.empty _,fun v => v.bound (V:=fun k => stars F k (d.cell k)) g,?_⟩
  rw [joinedFamily,join_span]
  exact swap_parts (B:=fun k => stars F k (d.cell k)) (fun k e => (g k e).span)

theorem Subtrees.located (q : Subtrees d s L h parts) (v : d.Inside s j L P) :
    Located (joinedFamily d L parts) L := by
  intro _ _ _ _ m
  exact m.place (fun k e _ _ _ _ w => ((q _ e).place w).more (v.subset _ e))

theorem local_relation (loc : Located Q L) :
    Related Q P (d.expose j) ↔ Related Q P (Spin.single j (vector j d L) (wall d L)) := by
  have e (w x) (a : Wedge.Raw Q w x) :
      Spin.single j (vector j d L) (wall d L) x = d.expose j x := by
    obtain ⟨_,_,y⟩ := a
    exact expose (loc y)
  constructor <;> intro r w x <;> rw [r] <;> apply exists_congr <;> intro y <;>
    apply and_congr_right <;> intro b <;> rw [e w y b]

/-! Apply the recorded contraction and pivot change to replacement children. A single positive-length certificate proves the full family of stretched realizations. -/
def assembled (d : Plate F n) (j : Fin n) (L : Set (Fin n))
    (parts : Fin n → FamilyOut F (Fin n)) :=
  Spin.installed (joinedFamily d L parts) d.price (wall d L) j (vector j d L)

def revise (d : Plate F n) (h : Fin n → Pile F) (parts : Fin n → FamilyOut F (Fin n)) :=
  {d with old := h, parts := parts}

theorem assembled_inside (v : d.Inside s j L P) (q : Subtrees d s L h parts) :
    (revise d h parts).Inside s j L (assembled d j L parts) :=
  ⟨v.child,v.subset,v.pinned,v.price,v.distinct,v.legal,
    (local_relation (d:=d) (j:=j) (q.located v)).mpr installed_raw⟩

theorem assembled_place (v : d.Inside s j L P) (q : Subtrees d s L h parts)
    (e : j ∈ L) : Located (assembled d j L parts) L := by
  rintro _ _ _ _ ⟨x,y,m,rfl,_⟩
  exact ((q.located v m).contract (wall d L)).shift e (vector j d L)

theorem assembled_real (v : d.Inside s j L P) (q : Subtrees d s L h parts)
    (original : Subtrees d s L d.old d.parts) (o : ∀ i, s i % 2 = 1)
    (a : 0 < t) (m : Realizes (stretch d.price j t) s P (stars F j L))
    (l : ℕ) (b : 0 < l) :
    Realizes (stretch d.price j l) s (assembled d j L parts) (stars F j L) := by
  have f := (local_relation (d:=d) (j:=j) (original.located v)).mp v.raw
  have r := earlier_span o (wall_law v) (approved v) (show 0 < (t : ℤ) by exact_mod_cast a)
    (original.real o) f m
  exact installed_valid o (wall_law v) (approved v) (q.real o) r (show 0 < (l : ℤ) by exact_mod_cast b)

end NR53.Branched.Rescan.Period
