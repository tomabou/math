import FastLDMI.Window.Gain.Bounds

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Tier Tier.Sectional Motion Conform Canopy
noncomputable section
namespace Carry
open Patch Foil MM
open Gain (full)
open Arms.Dag (steps)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j h k r : V} {E F J t : Finset V} {m σ : V → V} {owner : V → Option V} {q : V → ℤ}
  {l u θ c : ℤ} {f g : V → K} {P : Book V K} {Y : Tier.Bin V K}
  {A B X Z : Matrix V V K} {M N L : Polar.Change V K}
  {x y z w o : Store V K} {v : Axis V} {n b e d : ℕ}
  {C R T : V → Prop} {a : V → Twig V K} {p p' : Twig V K}
  {D δ δ' : Decision V K} {order : List V} {b₀ : Bed V K} {κ : ℕ} {π : Foil.Plate V K} {ρ : V → V → MM.Result K}

def pending (m : V → V) (f : V → K) : Decision V K := ⟨m,fun _ => .off,f⟩

def contains (S : Finset V) (f : V → K) := ∀ ⦃i⦄, f i ≠ 0 → i ∈ S

def part (S : Finset V) (m : V → V) (f : V → K) := fun i => if m i ∈ S then f i else 0

def waiting (m : V → V) (D : Decision V K) (f : V → K) :=
  part (Motor.consumed m D)ᶜ m f

def after (m : V → V) (D : Decision V K) (f : V → K) := D.rate + waiting m D f

theorem mix_mul (t : ∀ i, δ'.rate i ≠ 0 → δ.rate (δ'.group i) = 0) :
    δ.mix * δ'.mix = 0 := by
  ext i j
  rw [Matrix.mul_apply,zero_apply]
  apply sum_eq_zero
  intro k _
  by_cases a : δ'.group j = k
  · subst k
    by_cases b : δ'.rate j = 0
    · simp [Decision.mix,b]
    simp [Decision.mix,t _ b]
  simp [Decision.mix,a]

theorem fusion (t : ∀ i, δ'.rate i ≠ 0 → δ.rate (δ'.group i) = 0) :
    δ.forward * δ'.forward = 1 + (δ.mix + δ'.mix) := by
  rw [Decision.forward,Decision.forward,Matrix.add_mul,Matrix.one_mul,Matrix.mul_add,
    Matrix.mul_one,mix_mul t,add_zero,add_assoc,add_comm δ'.mix]

theorem parts (S : Finset V) (m : V → V) (f : V → K) (w : ∀ i, m (m i) = m i) :
    (pending m (part Sᶜ m f)).forward * (pending m (part S m f)).forward =
      (pending m f).forward := by
  have p (i : V) (a : (pending m (part S m f)).rate i ≠ 0) :
      (pending m (part Sᶜ m f)).rate ((pending m (part S m f)).group i) = 0 := by
    by_cases h : m i ∈ S
    · simp [pending,Decision.rate,w]
    exact (a (by simp [pending,Decision.rate,part,h])).elim
  rw [fusion p,Decision.forward]
  congr 1
  ext i j
  by_cases h : m j ∈ S <;> simp [pending,Decision.mix,Decision.rate,part,h]

theorem blank {D : Decision V K} (z₀ : Tier.Move P Y x L D u θ) (v : i ∉ full D) :
    D.rate i = 0 := by
  simp only [Decision.rate,z₀.blank (Gain.mem_full.not.mp v),ite_self]

theorem zeroed {S : Finset V} (a : contains S f) (b : i ∉ S) : f i = 0 :=
  by by_contra n; exact b (a n)

end Carry

end
end FastLDMI.Gliding
