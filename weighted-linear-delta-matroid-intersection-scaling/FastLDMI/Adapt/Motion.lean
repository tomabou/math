import FastLDMI.Adapt.Done
import FastLDMI.Sweep

/-!
# Applying the chosen sequence to the physical alternating matrix

The hub and correction arrays are built from the adaptive output. The
geometric zones used to pay for a product may contain the actual scopes.
-/

namespace FastLDMI.Adapt

open Matrix Finset LDMI Polar Polar.Frontier MM MM.Schur TimeSplit Sweep
open scoped Matrix
noncomputable section

variable {cutoff : Bool}
variable {K : Type} [Field K] {m n k r p H u M N : ℕ} {d : Bank} {C ε : ℝ}
  {i j b : Fin n} {t s : Fin k} {f g x y : Fin n → K}
  {q : Fin n → ℤ} {ℓ : Fin k → ℤ} {Z : Zones k n}
  {X Y V : Rect K k n}
variable {a : Stage K n} {w v : Fin k → Stage K n} {o : Output K k n}

theorem ordered_iff : Ordered Z ↔ Nested Z := by
  constructor
  · exact fun y i j w x z a b =>
      ⟨fun c => y _ _ w _ a c _ b,fun c => y _ _ w _ b c _ a⟩
  · exact fun y i j w x a c z b => (y i j w _ _ a b).mp c

def Output.hub (o : Output K k n) (i : Fin k) := (o.step i).hub
def Output.rho (o : Output K k n) : Rect K k n := of fun i => (o.step i).rho

theorem Done.support (e : GoodAt cutoff X Z ℓ q o) (r : Ordered Z) (h : Z.Support X) :
    Z.Support o.rho := by
  intro i j nz
  rw [← (e.row i i.isLt).zone]
  exact (e.scoped r h i.isLt).2 j nz

theorem Done.local (e : GoodAt cutoff X Z ℓ q o) (r : Ordered Z) (h : Z.Support X)
    (W : Zones k n) : Sweep.Local (fans o.rho W) Z := by
  intro i j u
  by_contra y
  exact u (e.support r h i j y)

theorem Done.motion (e : GoodAt cutoff X Z ℓ q o) (W : Zones k n) (i : Fin k) :
    move (fans o.rho W) o.hub i = (fan (o.step i).hub (o.step i).norm)⁻¹ :=
  (e.row i i.isLt).valid.move.symm

theorem Done.zero (e : GoodAt cutoff X Z ℓ q o) (i : Fin k) : o.rho i (o.hub i) = 0 :=
  (e.row i i.isLt).valid.zero

def motion (d : Bank) (H : ℕ) (o : Output K k n) (W Z : Zones k n)
    (A : Sq K n) : Result (Sweep.Tables K k n) :=
  let a := tabulate (Bound.given k) fun i => ⟨(o.step i).hub,1+2+1⟩
  let b := tabulate (Bound.given k) fun i => ⟨(o.step i).rho,1+2+1⟩
  let c := tabulate (Bound.given k) fun _ => ⟨false,1⟩
  let t := Sweep.run d H ⟨of b.value,W,c.value⟩ a.value Z A
  ⟨t.value,1+a.cost+1+b.cost+1+c.cost+1+3+5+t.cost⟩

theorem motion_spec (z : Regime d ε C H n u M) (y : GoodAt cutoff X Z ℓ q o) (r : Ordered Z)
    (s : Z.Support X) (cap : k ≤ n) {W : Zones k n} (c : W.Convex) (h : W.Bounded H)
    (w : ∀ i j, Z i j → W i j) (A : Sq K n) :
    Sweep.Correct (fans o.rho W) o.hub Z A (motion d H o W Z A).value ∧
    (motion d H o W Z A).cost ≤ (charge C ε n+64)*n^2*u := by
  have v : W.Support o.rho := fun i j t => w i j (y.support r s i j t)
  obtain ⟨a,b⟩ := p4 z o.rho W Z (supported _ _ c h v) cap o.hub A
  simp only [motion,tabulate_uniform]
  refine ⟨a,?_⟩
  change 1+loopCost k 4+1+loopCost k 4+1+loopCost k 1+1+3+5+
    (Sweep.run d H (fans o.rho W) o.hub Z A).cost ≤ _
  have d₁ : 1+loopCost k 4+1+loopCost k 4+1+loopCost k 1+1+3+5 ≤ 64*n^2 := by
    unfold loopCost
    nlinarith [z.positive]
  have d₂ := d₁.trans (Nat.le_mul_of_pos_right _ z.up)
  rw [Nat.add_mul,Nat.add_mul]
  omega

theorem motion_change {A : Sq K n} {W : Zones k n} {t : Sweep.Tables K k n}
    (y : GoodAt cutoff X Z ℓ q o) (a : Alt A) (e : Sweep.Correct (fans o.rho W) o.hub Z A t)
    (i : Fin k) :
    let B := (fan (o.step i).hub (o.step i).norm)⁻¹
    current A (fans o.rho W) t.rows (i.val+1) =
      Bᵀ * current A (fans o.rho W) t.rows i.val * B := by
  rw [e.change a y.zero,y.motion]

end
end FastLDMI.Adapt
