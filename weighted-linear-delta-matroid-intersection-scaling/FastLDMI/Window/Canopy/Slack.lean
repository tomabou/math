import FastLDMI.Window.Stride.Rejoin

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Tier Tier.Sectional Conform Foil Spool Stride
noncomputable section
namespace Canopy
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j h k r : V} {C H J D E : Finset V} {m σ : V → V} {q : V → ℤ}
  {l t : ℤ} {f g : V → K} {P : Book V K} {Y : Tier.Bin V K}
  {A B X Z : Matrix V V K} {M N L : Polar.Change V K}
  {x y z w o : Store V K} {v : Axis V} {n b e d : ℕ}
  {R T : V → Prop} {c : V → Twig V K} {a : Bed V K} {p : Twig V K}
  {d₀ d₁ : Board V K} {order order' : List V}
/-- Permitted violations of the clipping condition in the top d
ordinary layers. A held edge stops the recursion. -/
inductive Slack (n : ℕ) (Y : Tier.Bin V K) : ℕ → (V → Prop) → V → Twig V K → Prop where
  | done {d C h a} (v : Tier.Clipped n Y C h a) : Slack n Y d C h a
  | next {d C h l f a c}
      (reg : ¬ Tier.Pinned Y C h)
      (kids : ∀ i, C i → Slack n Y d (Arbor.region C a.m (a.m i)) (a.m i) (c (a.m i))) :
      Slack n Y (d+1) C h (.fork l f a c)

theorem Slack.zero (u : Slack n Y 0 R h p) : Tier.Clipped n Y R h p := by
  cases u with | done a => exact a

theorem Slack.cut (u : Slack n Y (d+1) R h (.fork l f a c)) (p : ¬ Tier.Pinned Y R h) :
    ∀ i, R i → Slack n Y d (Arbor.region R a.m (a.m i)) (a.m i) (c (a.m i)) := by
  cases u with
  | next _ z => exact z
  | done z =>
    cases z with
    | fork _ _ y => exact fun i m => .done (y _ m)
    | held n => exact (p n).elim

theorem Slack.raise (u : Slack n Y d R h p) : Slack n Y (d+1) R h p := by
  induction u with
  | done a => exact .done a
  | next a _ ih => exact .next a ih

def Guarded (Y : Tier.Bin V K) (R : V → Prop) (h : V) (p : Twig V K) :=
  ∀ l f a c, p = .fork l f a c → Tier.Pinned Y R h

theorem Slack.guarded (u : Slack n Y d R h p) (e : Guarded Y R h p) : Tier.Clipped n Y R h p := by
  cases u with
  | done a => exact a
  | next a => exact (a (e _ _ _ _ rfl)).elim

def cut (m : V → V) (i : V) := Crown.part univ m i

@[simp] theorem mem_cut : i ∈ cut m j ↔ m i = m j := by simp [cut]

theorem as_clan (m : V → V) (i : V) : (· ∈ cut m i) = clan m i := by ext; exact mem_cut

theorem as_part (s : Closed m (· ∈ C)) (p : i ∈ C) :
    cut m i = Crown.part C m i := by
  ext j; rw [mem_cut,Crown.mem]; exact (and_iff_right_of_imp fun e => (s e).mpr p).symm

theorem inside_group (s : Closed m (· ∈ C)) (p : i ∈ C) : cut m i ⊆ C :=
  fun _ y => (s (mem_cut.mp y)).mpr p

theorem same_cut (a : Mirror P Y x y A) (i : V) : cut y.m i = cut x.m i := by
  ext; rw [mem_cut,mem_cut,a.labels]

end Canopy

end
end FastLDMI.Gliding
