import Rank2.Online.Address
import Rank2.Forest.Detect
import Rank2.Forest.Tie

/-! Selecting a nonzero entry at each requested site.
The selected indices are available to continuation code without
materializing a dense map on inactive sites. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Circuit
open Internal Duo

variable {m w h : ℕ} {K J T : Type} [Field K] [DecidableEq K]
    {P : Palette m J T K} {c : J} {i : Fin m}
    {A : Wire} {g : Gauge K} {x : A K}
    {q : Reader A (Key m J T)} {B : Support m} {z : Fin m → Fin 2}

def chooseIndex (c : J) (q : Reader A (Key m J T)) (i : Fin m) : Select A (Fin 2) :=
  .branch (.isZero (q (.terminal (i,0) c))) (.label 1) (.label 0)

theorem idx_ok (c : J) (hq : Supplies g q x P.read w h) (i : Fin m) :
    Selects g (chooseIndex c q i) x (fun y => y = pivotIndex (probe P c) i) (w+2) h := by
  classical
  have hr := hq (.terminal (i,0) c)
  rw [←Nat.add_zero (w+2),←max_self h]
  refine Arrives.zero hr ?_ ?_
  · intro he
    exact Arrives.label ⟨Eq.symm (ite_eq_left he),rfl⟩
  · intro he
    exact Arrives.label ⟨Eq.symm (ite_eq_right he),rfl⟩

def anchors (B : Support m) (c : J) (q : Reader A (Key m J T)) : Select A (Fin m → Fin 2) :=
  (Flow.collect (fun i : {i // B i = true} => chooseIndex c q i)).bind fun r =>
    .label (fun i => if h : B i then r ⟨i,h⟩ else 0)

theorem anchors_ok (B : Support m) (c : J) (hq : Supplies g q x P.read w h) :
    Selects g (anchors B c q) x
      (fun z => ∀ i, B i = true → z i = pivotIndex (probe P c) i) (count B*(w+2)) h := by
  have he := Selects.collect (V := fun (_ : {i // B i = true}) => Fin 2)
    (v := fun _ => w+2) (fun i => idx_ok c hq i)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_subtype,nsmul_eq_mul] at he
  refine he.map ?_
  intro r hr i hi
  simp only [dite_eq_left hi]
  exact hr ⟨i,hi⟩

def air (B : Support m) (c : J) (z : Fin m → Fin 2) : List (Test (Key m J T)) :=
  (Online.ordered (Finset.univ.filter fun i => B i)).flatMap fun i => [.single (entry (i,z i) c)]

theorem air_weight : weight (air (T := T) B c z) ≤ 8*count B := by
  apply (weight_bind (n := 8) (l := (Online.ordered (Finset.univ.filter fun i => B i)))
    (f := fun i => [Test.single (entry (T := T) (i,z i) c)]) (fun _ _ => by simp)).trans
  simp [count]

omit [DecidableEq K] in
theorem air_iff : Clear P.read (air B c z) ↔ ∀ i, B i = true → P.R (i,z i) c ≠ 0 := by
  simp [air,clear_bind]

omit [DecidableEq K] in
theorem air_live (h : Clear P.read (air B c z)) : Live B (probe P c) := by
  intro i hi he
  exact air_iff.mp h i hi (congrArg (fun u : Vec K => u (z i) ()) he)

omit [DecidableEq K] in
theorem air_clear (h : Live B (probe P c))
    (hz : ∀ i, B i = true → z i = pivotIndex (probe P c) i) :
    Clear P.read (air B c z) := by
  refine air_iff.mpr (fun i hi => ?_)
  rw [hz i hi]
  exact pivot_ne (h i hi)

end Rank2.Forest.Circuit
