import NR53.RapidLink
import NR53.BalancePoint

/-! The first change of the pivot on one axis. Depth is counted from the outside of the stack. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Reader.Collect.Splitter
open Roll Finset Front Wedge Wedge.Spin Rapid
open scoped Classical
variable {F : Type} [Field F] {n q l m u b c e : ℕ} {z : Layer F}
  {i j k : Fin n} {a p s π : Fin n → ℤ} {h : Fin n → Pile F} {d : Plate F n}
  {L : Set (Fin n)} {P : FamilyOut F (Fin n)} {x y : Pile F} {ι : Type*}
open Front.Pile

def Stays (x : Pile F) (j q : ℕ) :=
  q < x.2.1 ∧ ∀ t ≤ q, lastPin x j t = j

theorem still_zero : Stays x b 0 ↔ 0 < x.2.1 := by simp [Stays,lastPin]

theorem still_next : Stays x b (q+1) ↔ (top x).2.1 = b ∧ Stays (Pile.pop x) b q := by
  constructor
  · rintro ⟨g,f⟩
    have u := f 1 (by omega)
    rw [pin_step] at u
    change (top x).2.1 = b at u
    refine ⟨u,by simp only [Pile.pop]; omega,?_⟩
    intro r l
    have h := f (r+1) (by omega)
    rwa [pin_step,u] at h
  rintro ⟨e,v,w⟩
  refine ⟨by simp only [Pile.pop] at v;omega,?_⟩
  rintro (_|r) l
  · rfl
  rw [pin_step,e,w _ (by omega)]

theorem stays_move (h : Same x y) : Stays x b q ↔ Stays y b q := by
  simp only [Stays,h.height,and_congr_right_iff]
  intro v
  exact forall_congr' fun t => forall_congr' fun w => by
    rw [h.pin (w.trans (v.le.trans_eq h.height.symm))]

theorem first_break (x : Pile F) (b : ℕ) : ∃ k, ¬ Stays x b k :=
  ⟨x.2.1,fun h => (lt_irrefl _) h.1⟩

def life (x : Pile F) (b : ℕ) := Nat.find (first_break x b)

theorem living : q < life x b ↔ Stays x b q := by
  constructor
  · exact fun h => of_not_not (Nat.find_min (first_break x b) h)
  intro h
  by_contra m
  have t := not_lt.mp m
  exact Nat.find_spec (first_break x b) ⟨t.trans_lt h.1,fun i e => h.2 i (e.trans t)⟩

theorem life_le (x : Pile F) (b : ℕ) : life x b ≤ x.2.1 :=
  Nat.find_min' (first_break x b) (fun h => (lt_irrefl _) h.1)

theorem same_nat {a b : ℕ} (u : ∀ i, i < a ↔ i < b) : a = b :=
  le_antisymm (le_of_not_gt (fun h => (lt_irrefl b) ((u b).mp h)))
    (le_of_not_gt (fun h => (lt_irrefl a) ((u a).mpr h)))

theorem after (h : Stays x b q) : life (sliceAt x q) b + q = life x b := by
  induction q generalizing x with
  | zero => rw [slice_zero,Nat.add_zero]
  | succ q ih =>
    obtain ⟨p,e⟩ := still_next.mp h
    rw [slice_step,← Nat.add_assoc,ih e]
    apply same_nat
    rintro (_|k)
    · simp only [living,still_zero]
      have l := e.1
      simp only [Pile.pop] at l
      omega
    rw [Nat.succ_lt_succ_iff,living,living,still_next]
    simp [p]

/-! The minimum of the individual lifetimes is exactly the certified uniform-block length. This identifies the sparse traversal with the existing one. -/
theorem still_clear (r : Sums c x) (a : Stays x b q) : clear x c b q = true := by
  induction q generalizing x with
  | zero =>
    rw [clear_iff]
    exact ⟨a.1,.inr (by rw [slice_zero])⟩
  | succ q ih =>
    have e := a.1
    obtain ⟨p,w⟩ := still_next.mp a
    have u : clear x c b 1 = true := by
      refine clear_iff.mpr ⟨by omega,?_⟩
      by_cases h : c = b
      · exact .inl h
      right
      rw [slice_step,slice_zero,own,own,r.head (by omega)]
      simp only [p,h,ite_false,add_zero]
    exact (next_clear u).mpr (ih r.pop w)

theorem in_band (g : Good n z) (a : pending z = true) :
    gate z q = true ↔ ∀ i < n, band z i = true → q < life (z.2.2 i) (pivot z) := by
  constructor
  · intro b i l p
    rw [living]
    induction q generalizing z with
    | zero => exact still_zero.mpr (band_info (l.trans_eq g.size.symm) p).1
    | succ q ih =>
      have v := g.mono _ 1 (by omega) b
      have w := g.single a v
      have y := ih (g.opened a).1 w.ready ((g.next_gate a v q).mp b) (by rw [w.equal];exact p)
      rw [child_cell (l.trans_eq g.size.symm) p,w.pin] at y
      exact still_next.mpr ⟨(w.live _ (l.trans_eq g.size.symm) p).2,y⟩
  intro b
  rw [(g.focus a).gate_test]
  intro i t v
  have l := t.trans_eq g.size
  exact still_clear (g.sums ⟨i,l⟩) (living.mp (b i l v))

theorem band_min (g : Good n z) (a : pending z = true) :
    0 < Rapid.width z ∧
    (∀ i < n, band z i = true → Rapid.width z ≤ life (z.2.2 i) (pivot z)) ∧
    ∃ i < n, band z i = true ∧ Rapid.width z = life (z.2.2 i) (pivot z) := by
  obtain ⟨b,c,d⟩ := Seek.spec (g.focus a).begin
  change 0 < Rapid.width z at b
  change gate z (Rapid.width z - 1) = true at c
  have l (i) (u : i < n) (w : band z i = true) : Rapid.width z ≤ life (z.2.2 i) (pivot z) := by
    have h := (in_band g a).mp c i u w
    omega
  refine ⟨b,l,?_⟩
  by_contra m
  apply Bool.false_ne_true
  refine d.symm.trans ((in_band g a).mpr ?_)
  intro i u w
  exact lt_of_le_of_ne (l i u w) fun e => m ⟨i,u,w,e⟩

end NR53.Phys.Reader.Collect.Splitter
