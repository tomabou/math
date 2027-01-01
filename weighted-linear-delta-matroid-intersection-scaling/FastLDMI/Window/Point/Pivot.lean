import FastLDMI.Window.Point.Clock

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Motion Star Scan
noncomputable section
namespace Point
open Cruise SpanRun Transit
open Tier.Sectional (remainder remainder_between)
open Canopy (cut Deep mem_cut)
open DTree (Index)
open Patch Foil Total Watch
open MM (Result)
open Polar.Port
open Arms.Dag (steps)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j h k : V} {F J t : Finset V} {m : V → V} {q : V → ℤ}
  {u θ c : ℤ} {P : Tier.Book V K} {Y : Tier.Bin V K}
  {A B X : Matrix V V K} {M L : Polar.Change V K}
  {x y z : Store V K} {v : Axis V} {u₀ : Axis (H V)} {n b d : ℕ}
  {R T : V → Prop} {D δ : Decision V K} {order : List V} {κ : ℕ}
  {f g : V → K} {z₁ : Trace (H V)} {r : H V → ℕ} {s : State (H V) K}

variable {a : V → Star.Kind} {l : ℤ} {f₀ g₀ k₀ : V → K}
  {ρ : V → V → Result K} {π : Plate V K}

variable (w : InForce x a t c z₁) (r₁ : Respects (-x.q) x.q x.B)
    (e : Calm x a) (σ : Designed x z₁ a f)
    (p : Parent x z₁ a i k) (d₀ : due x.m x.q a i)

variable (b₀ : ∀ i j, x.B i j ≠ 0 → x.m i ≠ x.m j)
  (τ : Slot x a g l)
  (δ₀ : Cruise.delay x.m x.q i = 2*l)
  (o : Safe x.m a (prices x.m a x.q l)
    ((Carry.pending x.m g).transformed (contact x f l)))
include w p d₀ b₀ δ₀

theorem trial :
    x.m k ≠ x.m i ∧ hit x.m a (prices x.m a x.q l) k i := by
  have t₀ := p.tight
  unfold Cruise.delay at δ₀
  have j := descends d₀.1 d₀.2.1
  refine ⟨apart w p d₀ b₀,?_,j,?_⟩
  · rw [p.on];decide
  simp only [prices,p.on,j,mul_neg_one]
  omega

include r₁ e σ τ o

theorem solve (n : g k = instant x.m x.q f l k) :
    g i = repair x f i k := by
  obtain ⟨v,h⟩ := trial w p d₀ b₀ δ₀
  have u₁ := o v h
  have k₁ := equality w.flow σ.scheduled δ₀ n
  have q₁ : (g + Cruise.through x.m x.q f l) i = g i := by
    simp [Cruise.through,δ₀]
  have h₀ := hold w r₁ e σ p d₀
  rw [contact,← add_transformed w.flow.fixed,Motion.Code.sparse,
    (τ.shear σ.scheduled).same_rate,q₁,k₁] at u₁
  simp only [Carry.pending] at u₁
  rw [repair,eq_div_iff p.nonzero]
  linear_combination -u₁ + g i * h₀

end Point

end
end FastLDMI.Gliding
