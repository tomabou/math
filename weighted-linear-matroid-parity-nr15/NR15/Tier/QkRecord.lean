import NR15.Tier.QjPeak
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Track
open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred NR53.Skew
open Finset Module Matrix NR15.Height
open scoped Classical
variable {F I : Type} [Field F]
variable [DecidableEq I] [Fintype I]
  {x y z : Wedge.Ext F (I → F)} {a b l w o d e β : ℤ}
  {p q s π : I → ℤ} {θ η : Option ℤ}
  {X Y : List I} {i j k : I} {L J Δ : Set I} {A : Form F (I → F)} {v : I → F}
  {B E : Wedge.Ext F (I → F) ≃ₗ[F] Wedge.Ext F (I → F)}
  {P Q R S : FamilyOut F I}
  {κ : Archive F I} {c : ℕ → Option ℤ} {m n t : ℕ}
  {r : Bool}

def cap (w : ℤ) (n : ℕ) (d : ℤ) := 5*w + 24*((n-1:ℕ):ℤ) - d

structure Record (β : ℤ) (θ : Option ℤ) (p : I → ℤ)
    (w : ℤ) (n : ℕ) (d : ℤ) (y : Wedge.Ext F (I → F)) : Prop where
  part : Space (shift β w θ) p (cap w n d) (wipe y)
  all : Space (shift β w θ) p (cap w n d + 4) y
  empty : n = 0 → y = 1 ∧ d = 0 ∧ w = 0

namespace Record

theorem finish (u : Record β θ p w n d y) (f : Exposure p s w b x y) (h : y ≠ 0) :
    d ≤ 24*(n:ℤ)+8 := by
  by_contra! k
  have v : cap w n d + 4 < 5*w-4 := by unfold cap;omega
  exact h (Spin.identical (tight f) (suppressed u.all v))

theorem init (p : I → ℤ) (β : ℤ) (θ : Option ℤ) (X : List I) (m : Even X.length) :
    Record β θ p (weight p X) X.length 0 (term F X) := by
  have v := (Space.init F (shift β (weight p X) θ) p X m).grow
    (show 5*weight p X ≤ cap (weight p X) X.length 0 by unfold cap;omega)
  exact ⟨wipe_space v,v.grow (by omega),fun h => by simp [List.length_eq_zero_iff.mp h,weight,term,word]⟩

theorem unit (p : I → ℤ) (β : ℤ) (θ : Option ℤ) :
    Record β θ p 0 0 0 (1 : Wedge.Ext F (I → F)) := init p β θ [] ⟨0,rfl⟩

theorem fork (u : Record β θ p w n d x) (v : Record β θ p a m e y) :
    Record β θ p (w+a) (n+m) (d+e) (x*y) := by
  by_cases i : n = 0
  · obtain ⟨rfl,rfl,rfl⟩ := u.empty i
    simpa only [i,zero_add,one_mul] using v
  by_cases j : m = 0
  · obtain ⟨rfl,rfl,rfl⟩ := v.empty j
    simpa only [j,add_zero,mul_one] using u
  let ψ := shift β (w+a) θ
  have b := ((u.all.reduce ψ).combine (v.all.reduce ψ)).grow
    (show cap w n d + 4 + 4 + (cap a m e + 4 + 4) + 8 ≤ cap (w+a) (n+m) (d+e)
      by unfold cap;omega)
  exact ⟨wipe_space b,b.grow (by omega),fun h => False.elim (by omega)⟩

theorem rise (u : Record β θ p w n d x)
    (h : v j = 1) (g : Allowed p s j v) (k : Legal p s A)
    (odd : ∀ i, s i % 2 = 1) (pos : 0 < l)
    (f : Exposure (stretch p j l) s w b z (peak p A j v x))
    (nonzero : n ≠ 0 → wipe (peak p A j v x) ≠ 0)
    (off : n = 0 → a = 0)
    (cost : n ≠ 0 → a ≤ earn θ η (p j - β*w) l) :
    Record β η (stretch p j l) w n (d+a) (peak p A j v x) := by
  by_cases i : n = 0
  · obtain ⟨rfl,rfl,rfl⟩ := u.empty i
    have q : peak p A j v 1 = 1 := by
      change focus j (push (rebase j (atPrice p j v)) ((exactForm p A).C 1)) = 1
      rw [(exactForm p A).one,map_one,focus_empty]
    rw [q,off i,i,zero_add]
    exact unit ..
  have y := peak_space u.part h g k odd pos (shift β w η)
  rw [shift_earn] at y
  have z := y.grow (show cap w n d - earn θ η (p j - β*w) l ≤ cap w n (d+a) from
    by unfold cap;have := cost i;omega)
  exact ⟨z,full_space z f (nonzero i),fun a => (i a).elim⟩

end Record
end NR15.Tier.Track
