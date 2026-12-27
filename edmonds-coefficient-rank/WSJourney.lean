import WSGrid
import WSScore
import BDProbe

/-!
# A deterministic search for a saturated center

The state stores a cumulative displacement z. The two probes use the original
array and the absolute arguments z and z+y, so inversion is never iterated
on a previously computed inverse. After the first unsuccessful scan, all
remaining iterations preserve the centre.
-/

set_option autoImplicit false
noncomputable section

namespace BoundedRank.WS
variable {F : Type} [Field F] {d n g L : ℕ} {s : Budget d}
    {x : Fin g → F} {D : Data d n F} {z : Point n F}

/-- Compare the old and new score, rejecting singular trials. -/
def improving (s : Budget d) (D : Data d n F) (z y : Point n F) : Bool :=
  match probe D z, probe D (z+y) with
  | some E, some E' => decide (score s E < score s E')
  | _, _ => false

def climb (s : Budget d) (L : ℕ) (x : Fin g → F) (D : Data d n F)
    (z : Point n F) : Point n F :=
  match findSmall L x (improving s D z) with
  | none => z
  | some y => z + y

def saturate (s : Budget d) (L : ℕ) (x : Fin g → F) (D : Data d n F) : Point n F :=
  (climb s L x D)^[count s n] 0

lemma improving_iff (hz : Reg D z) (y : Point n F) :
    improving s D z y = true ↔
      Reg (change D z) y ∧ score s (change D z) < score s (change (change D z) y) := by
  have old : probe D z = some (change D z) := probe_eq_some.mpr ⟨hz,rfl⟩
  by_cases good : Reg (change D z) y
  · have new : probe D (z+y) = some (change (change D z) y) :=
      probe_eq_some.mpr ⟨(hz.translate_iff y).mpr good,change_add hz good⟩
    simp [improving,old,new,good]
  · have bad : probe D (z+y) = none := probe_eq_none.mpr (mt (hz.translate_iff y).mp good)
    simp [improving,old,bad,good]

theorem climb_cases (s : Budget d) (L : ℕ) (x : Fin g → F) (hz : Reg D z) :
    (Saturated s L (grid x) (change D z) ∧ climb s L x D z = z) ∨
    ∃ y, Rise s L (grid x) (change D z) y ∧ climb s L x D z = z+y := by
  unfold climb
  cases e : findSmall L x (improving s D z) with
  | none =>
    refine Or.inl ⟨?_,rfl⟩
    rintro ⟨y,small,good⟩
    exact findSmall_none.mp e ⟨y,small,(improving_iff hz y).mpr good⟩
  | some y =>
    obtain ⟨small,good⟩ := findSmall_some e
    exact Or.inr ⟨y,⟨small,(improving_iff hz y).mp good⟩,rfl⟩

theorem climb_iterate (s : Budget d) (L : ℕ) (x : Fin g → F)
    (fuel : ℕ) (hz : Reg D z) (len : count s n ≤ score s (change D z) + fuel) :
    ∃ u r, Journey s L (grid x) (change D z) u r ∧ (climb s L x D)^[fuel] z = z+u := by
  induction fuel generalizing z with
  | zero =>
    refine ⟨0,0,.stop ?_,by simp⟩
    rintro ⟨y,_,_,up⟩
    have := score_le s (change (change D z) y)
    omega
  | succ fuel ih =>
    rcases climb_cases s L x hz with ⟨sat,eq⟩ | ⟨y,up,eq⟩
    · exact ⟨0,0,.stop sat,by rw [Function.iterate_fixed eq,add_zero]⟩
    have reg := (hz.translate_iff y).mpr up.2.1
    have rest : count s n ≤ score s (change D (z+y)) + fuel := by
      rw [change_add hz up.2.1]
      have := up.2.2
      omega
    obtain ⟨u,r,tr,e⟩ := ih reg rest
    rw [change_add hz up.2.1] at tr
    exact ⟨y+u,r+1,.step up tr,by rw [Function.iterate_succ_apply,eq,e,add_assoc]⟩

theorem saturate_ok (s : Budget d) (L : ℕ) (x : Fin g → F) (D : Data d n F) :
    ∃ r, Journey s L (grid x) D (saturate s L x D) r := by
  obtain ⟨u,r,tr,e⟩ := climb_iterate s L x (count s n) (show Reg D 0 by simp)
    (Nat.le_add_left _ _)
  simp only [change_zero,zero_add] at tr e
  exact ⟨r,by rw [saturate,e]; exact tr⟩

section Height
variable [Height F] {H Z : ℕ}

theorem climb_height (s : Budget d) (L : ℕ) (D : Data d n F)
    (hx : ∀ j, ht (x j) ≤ H) (hz : ∀ i, ht (z i) ≤ Z) (i : Fin n) :
    ht (climb s L x D z i) ≤ Z + (H+1) := by
  unfold climb
  cases e : findSmall L x (improving s D z) with
  | none => exact (hz i).trans (Nat.le_add_right _ _)
  | some y =>
    have hy := small_height hx (findSmall_some e).1 i
    exact (ht_add (z i) (y i)).trans (by have := hz i; omega)

theorem iterate_height (s : Budget d) (L : ℕ) (D : Data d n F)
    (hx : ∀ j, ht (x j) ≤ H) (k : ℕ) (i : Fin n) :
    ht ((climb s L x D)^[k] 0 i) ≤ k*(H+1) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',Nat.succ_mul]
    exact climb_height s L D hx ih i

theorem saturate_height (s : Budget d) (L : ℕ) (D : Data d n F)
    (hx : ∀ j, ht (x j) ≤ H) (i : Fin n) :
    ht (saturate s L x D i) ≤ count s n * (H+1) :=
  iterate_height s L D hx _ i

end Height
end BoundedRank.WS
