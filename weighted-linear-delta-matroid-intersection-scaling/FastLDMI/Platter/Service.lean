import FastLDMI.Platter.Issue

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Platter
open Global Global.Finder Polar Bundle Arms Arbor Scaling Small Pulse Redo
noncomputable section
set_option synthInstance.maxSize 1800
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {P : Input V K} {L A : Matrix V V K} {x : Bed V K} {X : Store V K}
    {m : V → V} {h i j : V} {H D : Finset V}
    {Y Y₀ W : Badge.Info V K} {z : V → Spoke.Cell V K}
    {N M R γ b c t n f g w a₀ : ℕ} {ε : ℝ} {useTies : Bool}
    {p : MM.Bank} {q : Arithmetic ε} {r : V ≃ Fin n}
    {e : Fin b → V} {idx : V → Fin b} {v : Axis V} {l : List V}
variable {y y' : State V K} {a : Record (Fin b) K}
variable {d : Plan ε V K} {π : V ≃ Fin d.axis.len}
    [DecidableEq K]

def service (d : Plan ε V K) (π : V ≃ Fin d.axis.len) (mate : V → V)
    (X : Store V K) (z : V → Spoke.Cell V K) (h : V)
    (e : Fin b → V) (idx : V → Fin b) (y : State V K) := do
  let u ← issue d mate X e idx h
  let z₀ ← Pulse.read z h
  let q ← ref X.q
  let A ← ref y.table
  let B ← ref u.vector
  let C ← repair d.axis π d.q d.menu d.N e q z₀ A B
  commit y e idx h u C

def cost (d : Plan ε V K) (γ f t c w b : ℕ) :=
  100+30*b+Tied.due d.N t c b+factor f γ d.N d.q*d.N*b*w

def Kept (P : Input V K) (X : Store V K) (L : Matrix V V K)
    (Y₀ : Badge.Info V K) (γ : ℕ) (H D : Finset V) (y : State V K) :=
  ∃ Y, Sound P X.toBed L Y₀ γ H D y Y

theorem service_ok (s : Scene d M γ f t c g w P X L Y₀ z) (π : V ≃ Fin d.axis.len)
    (p : P.mate h ≠ h) (u : Piece d X g h e idx)
    (l : h ∉ D) (r : Kept P X L Y₀ γ (d.high g X.m) D y) :
    (service d π P.mate X z h e idx y).Ensures (Kept P X L Y₀ γ (d.high g X.m) (insert h D))
      (cost d γ f t c w b) := by
  obtain ⟨Y,r⟩ := r
  obtain ⟨W,a,v⟩ := u.issued s p
  have z₀ := s.range h (mem_sons.mpr ⟨mem_univ _,u.fixed⟩)
  have m := repair_ok d.axis π d.q s.budget s.positive (u.eligible s) s.space s.product
    s.forest.toSurface s.alt u.layout (idx h) u.head (s.solved u.fixed) z₀ r.visible (r.unvisited _ l)
    (show Site P X.toBed L h W from ⟨a.supported,a.correct⟩)
  rw [← r.table] at m
  have c₀ := commit_ok r u.layout u.back u.permitted a
  unfold service
  apply Ensures.mono
  · apply Pulse.fixed v.1 v.2
    apply after_time (le_refl 3)
    apply local_read
    apply local_read
    apply local_read
    apply Pulse.fixed m.1 m.2
    exact c₀.post fun _ h => ⟨_,h⟩
  unfold cost
  omega

theorem Plan.minimum (d : Plan ε V K) (γ f t c : ℕ) :
    5000+factor f γ d.N d.q+1154*t*discount d.N c ≤ d.bill γ f t c := by
  rw [Plan.bill,add_mul]
  exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (discount_pos ..)) _

theorem charge (s : Scene d M γ f t c g w P X L Y₀ z)
    (p : 0 < b) (l : b ≤ Fintype.card V) (a : narrow d.ties d.N g b) :
    1000+500*d.axis.len+500*b+cost d γ f t c w b ≤ d.fee γ f t c w b := by
  have e : b+1 ≤ d.N := by have := s.room; omega
  have t₀ := a.due p e s.scale c t
  have u := a.eligible p (by omega) s.scale
  have h := Nat.mul_le_mul_right w (Nat.mul_le_mul_right b (Nat.mul_le_mul_right d.N
    (d.minimum γ f t c)))
  unfold Plan.fee
  apply le_trans _ h
  have m : 1 ≤ d.N := s.pos
  have r : 1 ≤ b := p
  unfold cost
  nlinarith only [t₀,cheap m u r,cheap s.space u r,cheap m u le_rfl,Nat.zero_le (d.N*b*w)]

end
end FastLDMI.Platter
