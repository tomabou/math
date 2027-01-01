import FastLDMI.Audit.Signed.Rungs
import FastLDMI.Blocking.Metadata

/-! # Bounds on the paid metadata reader, including private rows and padding -/

open LDMI Finset
namespace FastLDMI.Audit.Signed
open HI HI.Frozen Blocking Blocking.Regions

variable {T I R K : Type} {D h : ℤ}

theorem Sized.arithmetic {b : ℤ} {k : ℕ} (a : Sized D b k) :
    0 ≤ D-b ∧ D-b ≤ D ∧ (k:ℤ)+k ≤ D ∧ ((k:ℤ)+1)+((k:ℤ)+1) ≤ D ∧
      0 ≤ D-b-((k:ℤ)+k) ∧ D-b-((k:ℤ)+k) ≤ D ∧
      0 ≤ b+(((k:ℤ)+1)+((k:ℤ)+1)) ∧ b+(((k:ℤ)+1)+((k:ℤ)+1)) ≤ D := by
  unfold Sized at a
  omega

theorem tariff_bounds {g : V T I R → ℤ} {p : Card T I R K} (a : Fits D g p)
    (s : 0 ≤ h ∧ h ≤ D) :
    0 ≤ (Print.tariff D h g p).value ∧ (Print.tariff D h g p).value ≤ D := by
  obtain ⟨x,y⟩ := p
  cases y with
  | source => exact s
  | step k =>
    have w : Sized D (g x) k := a
    exact ⟨w.arithmetic.2.2.2.2.1,w.arithmetic.2.2.2.2.2.1⟩
  | out k e =>
    have w : Sized D (g x) k := a
    exact w.arithmetic.2.2.2.2.2.2

variable [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] [Fintype I] [Fintype R] [Field K]
    {F : Frozen T I R K} {d : ℕ} {M : Mat (Axes T I) K}
    {P : Finset (Finset (V T I R))} {H : Finset (V T I R)}
    {u : Family T I R K} {B : Stock T I R K}
    {U : Type} [DecidableEq U] [Fintype U] {q : Regions.Layout T I R K U}

theorem grade_bounds (r : Indexed F d P H B q) (f : Focus M F d P H)
    (t : Truth M F d P u) (a : Ready F d P u B) (p : Bottom F d H h) (i : U) :
    let z := Print.grade (2*F.atCut d H) h (base F d) (q.read i)
    0 ≤ z.value ∧ z.value ≤ 2*(d:ℤ)+1 := by
  have z := local_clock f
  have h' := bottom f p
  cases e : q.read i with
  | none => exact ⟨le_rfl,by change (0:ℤ) ≤ _;omega⟩
  | some w =>
    obtain ⟨v,b⟩ := w
    have l := tariff_bounds (fits r f t a p e)
      (show 0 ≤ h ∧ h ≤ 2*F.atCut d H from by omega)
    cases b <;> simp only [Print.grade,Bool.false_eq_true,if_false,if_true] <;> omega

theorem printed {m : ℕ} {s : RackImage T I R K m} (r : Indexed F d P H B s.model)
    (f : Focus M F d P H) (t : Truth M F d P u) (a : Ready F d P u B)
    (p : Bottom F d H h) (i : Deck.Addr m) :
    let z := Print.grade (2*F.atCut d H) h (base F d) (s.read i)
    z.value = prices s.model F d H h i ∧ z.cost ≤ 22 ∧
      0 ≤ z.value ∧ z.value ≤ 2*(d:ℤ)+1 := by
  obtain ⟨eq,k⟩ := Print.grade_spec (2*F.atCut d H) h (base F d) s i
  exact ⟨eq,k,grade_bounds r f t a p i⟩

end FastLDMI.Audit.Signed
