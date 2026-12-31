import Rank2.Forest.InnerBuild
import Rank2.Forest.Pointers

/-! Lifting a compressed scalar defect to a permanently usable
witness on the original indices. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Inner
open Internal Circuit Bundle Component Transfer Pencil

variable {m p k : ℕ} {K : Type} [Field K] {T : Type}
    {B : Support m} {U : Tree B} {σ : Fin k ↪ Fin m} {a : Left m K}
    {C S : Mid m K} {b : Right m K} {R : EntryTable m p K} {v u : Probe p K}
    {c : Fin p} {z : Defect k} {x : Fin k → K}

def Defect.pins (z : Defect k) (h : Covers σ B) (i : Fin m) :=
  if hi : B i then z.pin (Component.locate h i hi) else 0

theorem pins_on {i : Fin m} (h : Covers σ B) (hi : B i = true) :
    z.pins h i = z.pin (Component.locate h i hi) := dite_eq_left hi

def Defect.seal (z : Defect k) (U : Tree B) (h : Covers σ B) (c : Fin p) :
    Seal B (Fin p) :=
  .locked B U c (z.pins h) (σ z.i) (σ z.j) z.tag (Inside.refl B) (mem h _) (mem h _)

theorem coeff_sub (a : Left m K) (C : Mid m K) (b : Right m K)
    (σ : Fin k ↪ Fin m) (i j : Fin k) (t : Tag) :
    Tag.coeff (subL σ a) (subB σ C) (subR σ b) i j t =
      Tag.coeff a C b (σ i) (σ j) t := by
  cases t <;> rfl

theorem Valid.full {h : Covers σ B}
    (hv : Valid (subTree U h) (subB σ C) (subR σ b) z) :
    (∀ i, B i = true → b (i,z.pins h i) () ≠ 0) ∧
    Tag.coeff (U.predicted C b) C b (σ z.i) (σ z.j) z.tag ≠ 0 := by
  constructor
  · intro i hi
    have he := hv.chosen (Component.locate h i hi)
    change b (σ (Component.locate h i hi),z.pin (Component.locate h i hi)) () ≠ 0 at he
    rw [locate_eq] at he
    rwa [pins_on h hi]
  · have he := hv.value
    rw [←Component.predicted,coeff_sub] at he
    exact he

theorem Valid.sealed {h : Covers σ B}
    (hv : Valid (subTree U h) (subB σ C) (subR σ (actual R c)) z)
    (hs : Bridge.Safe (subTree U h) (subB σ C) (subR σ (actual R c))) :
    Clear (Board.place C R v u).read ((z.seal U h c).guards .inl) := by
  have he := (Component.safe U C _ h).mp hs
  have ht : U.Oriented (Board.place C R v u).C
      (Duo.probe (Board.place C R v u) (.inl c)) := he.edges
  rw [Defect.seal,Seal.guards,clear_cons]
  exact ⟨(Circuit.bad_iff _ _ ht (mem h z.i) (mem h z.j)).mpr hv.full.2,
    tie_iff.mpr ⟨hv.full.1,ht⟩⟩

theorem actual_move (C S : Mid m K) (R : EntryTable m p K) (c : Fin p) :
    actual (moveR C S R) c = moveR C S (actual R c) := by
  ext i ⟨⟩
  rfl

theorem lifted {h : Covers σ B}
    (hv : Result (subTree U h) (subB σ C) (subR σ (actual R c)) z x)
    (v u : Probe p K) :
    ∃ S, Resolves C (scales (Bundle.extend σ x)) S ∧
      Clear (Board.place (advance C S) (moveR C S R) v u).read ((z.seal U h c).guards .inl) := by
  obtain ⟨S,hS,hs,he⟩ := hv
  refine ⟨_,Palette.insert_resolves _ _ hS,Valid.sealed ?_ ?_⟩
  · rw [actual_move,Component.moveC,Component.moveb]
    exact he
  · rw [actual_move,Component.moveC,Component.moveb]
    exact hs

end Rank2.Forest.Inner
