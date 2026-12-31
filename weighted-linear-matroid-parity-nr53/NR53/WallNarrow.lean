import NR53.WallCombine
import UMP.ShellBandSparse

/-! If a response has at most two nonzero physical coordinates the first two surviving addresses represent the full response. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace NR53.Ladder.Wall
open Finset UMP.HI UMP.HI.Reverse UMP.HI.PhaseLink UMP.HI.PhaseLink.Reduced
open UMP.HI.Face.Stair UMP.HI.Face.Stair.Layout UMP.Dictionary
open Bands Ordinary
variable {F : Type} [Field F] [DecidableEq F] {n r a b k N : ℕ}
    {s : Selection n} {Z : Selection r} {A : Mat F r n} {u : Answer}
    {t : UMP.HI.State (Node n r N) F}
    {ps : List (UMP.Frozen.Pivot (Node n r N))} {T : UMP.Stored.Packed F s Z}
    {x y : Node n r N} {ds : List (Step2 (Node n r N))}
    {o : WallOutput s Z t a} {v : Feed F}
open Ordinary.HI.Capture
variable {X : Type} {ι : Type*} {U : ι → ℝ}
  {w : Atlas F}
local notation "Λ" => Node n r N ⊕ Node n r N
local notation "Γ" => ShellGroup s Z t a

variable {H C D : Static.Wall n r N} {i j l : ℕ}
    {p q : Node n r N × Node n r N} {stock : Depot F}
local notation "δ₀" => UMP.Frozen.Chart.positivePart (Config.frozen (Reverse.setup s Z N) t a)
local notation "δ₁" => keptPairs s Z t a
local notation "sub₀" => cuts s Z t a
local notation "tr₀" => ds.map Step2.pivot

namespace Mixture
variable {b : Mixture F} {v v₁ v₂ : Node n r N ⊕ Node n r N → F}
open UMP.Shell.Chain

def Represents (s : Selection n) (Z : Selection r) (t : UMP.HI.State (Node n r N) F) (a : ℕ)
    (b : Mixture F) (v : (Λ) → F) :=
  ∀ f : Address → F, ∀ g : (Λ) → F, (∀ i, Both s Z t a i → f (coord HI.ident i) = g i) →
    b.applyTo f = ∑ i, v i * g i

section
omit [DecidableEq F]
theorem represents (h : Codes s Z t a b.1.2 v₁) (g : Codes s Z t a b.2.2 v₂) :
    Represents s Z t a b (b.1.1 • v₁ + b.2.1 • v₂) := by
  intro f y e
  rw [applyTo,h _ _ e,g _ _ e,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp [add_mul,mul_assoc]

theorem Represents.coordinate (h : Represents s Z t a b v) (i : (Λ)) :
    b.spot (coord HI.ident i) = v i := by
  unfold spot
  rw [h _ (fun j => if j = i then 1 else 0)]
  · simp
  · intro j _
    exact if_congr numAt_inj.eq_iff rfl rfl

theorem Represents.exists_nz (h : Represents s Z t a b v)
    {x : Address} (e : b.spot x ≠ 0) :
    ∃ i, v i ≠ 0 ∧ coord HI.ident i = x := by
  unfold spot at e
  rw [h _ (fun i => if serial (coord HI.ident i) = serial x then 1 else 0) (fun _ _ => rfl)] at e
  obtain ⟨i,_,ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero e
  simp [serial_inj.eq_iff] at ne
  exact ⟨i,ne.2,ne.1⟩

theorem Represents.bound (h : Represents s Z t a b v) (c : Band.Two v)
    {x y z : Address} (u : b.spot x ≠ 0) (g : b.spot y ≠ 0)
    (l : b.spot z ≠ 0) (p : y ≠ x) : z = x ∨ z = y := by
  obtain ⟨i,j,e⟩ := c
  obtain ⟨i₀,b₀,rfl⟩ := h.exists_nz u
  obtain ⟨i₁,b₁,rfl⟩ := h.exists_nz g
  obtain ⟨i₂,b₂,rfl⟩ := h.exists_nz l
  rcases e _ b₀ with rfl|rfl <;> rcases e _ b₁ with f|f <;> rcases e _ b₂ with k|k <;> grind

theorem Represents.piece (h : Represents s Z t a b v) (x : Address) (f : Address → F) :
    b.spot x * f x = ∑ i, if coord HI.ident i = x then v i * f (coord HI.ident i) else 0 := by
  unfold spot
  rw [h _ (fun i => if serial (coord HI.ident i) = serial x then 1 else 0)
    (fun _ _ => rfl),Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  by_cases e : coord HI.ident i = x <;> simp [serial_inj.eq_iff,e]

end
theorem Represents.codes (h : Represents s Z t a b v) (c : Band.Two v) :
    Codes s Z t a b.combine v := by
  intro f g u
  rw [← h _ _ u, h _ (fun i => f (coord HI.ident i)) (fun _ _ => rfl)]
  simp only [sample,combine]
  rcases first_ok (b := b) with ⟨p,d⟩|⟨p,e⟩
  · have hv : v = 0 := funext (fun i => (h.coordinate i).symm.trans (d _))
    have sec : b.second.2 = 0 := second_ok.elim And.left
      (fun w => w.1 (w.2.2.symm.trans (d _)) |>.elim)
    simp [p,hv,sec]
  · rw [← e,h.piece]
    rcases second_ok (b := b) with ⟨q,d⟩|⟨q,j,k⟩
    · rw [q,zero_mul,add_zero]
      apply sum_congr rfl
      intro i _
      split
      · rfl
      · rename_i m
        rw [← h.coordinate,d _ m,zero_mul]
    · rw [← k,h.piece,← Finset.sum_add_distrib]
      apply sum_congr rfl
      intro i _
      by_cases h₀ : v i = 0
      · simp [h₀]
      have hh := h.bound c (by rw [e];exact p : b.spot b.first.1 ≠ 0)
        (by rw [k];exact q : b.spot b.second.1 ≠ 0) (show b.spot (coord HI.ident i) ≠ 0 by rw [h.coordinate]; exact h₀) j
      rcases hh with f|f <;> simp [f,j,Ne.symm j]

end Mixture

end NR53.Ladder.Wall
