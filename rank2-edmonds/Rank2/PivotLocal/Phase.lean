import Rank2.PivotLocal.Cycle

/-! Bound the number of successful calls by the incoming rank gap. A failure certifies the outgoing bound. -/
set_option autoImplicit false
set_option exponentiation.threshold 10000
noncomputable section
namespace Rank2.PivotLocal
open Large Matrix Finset Module Run Code Scheme Transfer Pencil Polynomial

variable {d n p m s f w H H' G b h k v a t : ℕ}
  {K : Type} [Field K] [DecidableEq K] {g : Gauge K} {v₀ : Data n p m K}
  {z : Fin d → K} {x y x' : Fin m → K} {D D' : Scene n p m K}
  {P : ℕ[X]} {c : Rig s f w H G H'} {q : Local.Improve.Step d n p m}

abbrev Walk (d n p m : ℕ) := Code (Board d n p m) (Board d n p m)

namespace Team
variable (o : Team d n p m s f w H G H' k t P)

def play : ℕ → Walk d n p m
  | 0 => .arg
  | i+1 => o.cycle.route (fun j => if j then play i else .arg)

def gap (v₀ : Data n p m K) (x : Fin m → K) :=
  Pencil.rank v₀ (Support.all m) - score v₀ x

theorem play_ok (hs : State v₀ x D) (hv : InputBound g b v₀) (hx : Stage.Bounded g h x)
    (hz : Stage.Alphabet g b z) (hb : 2 ≤ b) (i : ℕ)
    (ha : h+i*(b+3) ≤ a) (hi : gap v₀ x < i) :
    ∃ y D', Stage.Bounded g (h+i*(b+3)) y ∧ State v₀ y D' ∧ gap v₀ y*k^2 ≤ 100*m ∧
      Meets ((o.play i).run (height g) (z,x,D.data)) (z,y,D'.data)
        (i*calls t w) (peak d m s f H G H' k a P) := by
  induction i generalizing x D h with
  | zero => exact False.elim (Nat.not_lt_zero _ hi)
  | succ i ih =>
    rw [Nat.succ_mul i] at ha
    obtain ⟨y,E,j,hy,he,hg,h₁⟩ := o.cycle_ok hs hv hx hz hb (a := a) (by omega)
    let r : Bool → Walk d n p m := fun j => if j then o.play i else .arg
    rw [play,Nat.succ_mul i,Nat.succ_mul i]
    cases j with
    | false =>
      have h₂ : Meets ((r false).run (height g) (z,y,E.data)) (z,y,E.data) 0 0 :=
        ⟨rfl,le_rfl,le_rfl⟩
      exact ⟨y,E,fun i => (hy i).trans (by omega),he,hg,
        (h₁.route (f := r) h₂).weaken (by omega) (by omega)⟩
    | true =>
      have hh := numeric_le v₀ (Support.all m) y
      change score v₀ x < score v₀ y at hg
      change score v₀ y ≤ _ at hh
      have hu : gap v₀ y < i := by unfold gap at *; omega
      obtain ⟨x',E',hx',he',hu',h₂⟩ := ih he hy (by omega) hu
      exact ⟨x',E',fun l => (hx' l).trans (by omega),he',hu',
        (h₁.route (f := r) h₂).weaken (by omega) (by omega)⟩

end Team

def Rapid (d n p m inGap outGap count work : ℕ) (price : ℕ → ℕ) (q : Walk d n p m) :=
  ∀ (K : Type) [Field K] [DecidableEq K] (g : Gauge K) (b h a : ℕ) (z : Fin d → K)
    (v₀ : Data n p m K) (x : Fin m → K) (D : Scene n p m K),
    State v₀ x D → InputBound g b v₀ → Stage.Bounded g h x → Stage.Alphabet g b z →
    2 ≤ b → h+count*(b+3) ≤ a → Team.gap v₀ x ≤ inGap →
    ∃ y D', Stage.Bounded g (h+count*(b+3)) y ∧ State v₀ y D' ∧ Team.gap v₀ y ≤ outGap ∧
      Meets (q.run (height g) (z,x,D.data)) (z,y,D'.data) work (price a)

theorem Team.rapid (o : Team d n p m s f w H G H' k t P) {i j : ℕ}
    (hk : 0 < k) (hj : 100*m ≤ j*k^2) :
    Rapid d n p m i j (i+1) ((i+1)*Team.calls t w)
      (fun a => Team.peak d m s f H G H' k a P) (o.play (i+1)) := by
  intro K _ _ g b h a z v₀ x D hs hv hx hz hb ha hi
  obtain ⟨y,E,hy,he,hg,h₁⟩ := o.play_ok hs hv hx hz hb _ ha (Nat.lt_succ_of_le hi)
  exact ⟨y,E,hy,he,Nat.le_of_mul_le_mul_right (hg.trans hj) (pow_pos hk _),h₁⟩

theorem Rapid.seq {i j l count₁ count₂ w₁ w₂ : ℕ} {h₁ h₂ : ℕ → ℕ}
    {p₁ p₂ : Walk d n p m} (ha : Rapid d n p m i j count₁ w₁ h₁ p₁)
    (hb : Rapid d n p m j l count₂ w₂ h₂ p₂) :
    Rapid d n p m i l (count₁+count₂) (w₁+w₂) (fun a => h₁ a + h₂ a) (p₁.seq p₂) := by
  intro K _ _ g b h a z v₀ x D hs hv hx hz hh hl hi
  rw [Nat.add_mul count₁] at hl
  obtain ⟨y,E,hy,he,hg,h₁'⟩ := ha K g b h a z v₀ x D hs hv hx hz hh (by omega) hi
  obtain ⟨x',E',hx',he',hg',h₂'⟩ := hb K g b _ a z v₀ y E he hv hy hz hh (by omega) hg
  rw [Nat.add_mul count₁,← Nat.add_assoc]
  exact ⟨x',E',hx',he',hg',(Code.seq_meets h₁' h₂').weaken le_rfl (max_le (Nat.le_add_right ..) (Nat.le_add_left ..))⟩

end Rank2.PivotLocal
