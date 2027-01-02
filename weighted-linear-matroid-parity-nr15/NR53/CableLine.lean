import NR53.CableFull

/-! The global physical matrix bordered by the recorded old column has one-dimensional kernel at every valid position. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge
open Matrix Finset Module Skew
variable {F I : Type} [Field F]
local notation "V" => I → F
local notation "P" => (I → F) × Dual F (I → F)
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)

namespace Spin
variable {B E : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}

variable [DecidableEq I] {p s q t u d : I → ℤ} {w b : ℤ} {x y : Ext F (I → F)}
  {i j k a : I} {l : ℤ} {X Y : List I} {v : I → F}
  {T U : Ext F (I → F) →ₗ[F] Ext F (I → F)}
  {A : Form F (I → F)} {L : Set I}
variable [Fintype I] {M N : Submodule F (Ext F (I → F))}
  {G R : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
variable {p' s' q' t' : I → ℤ}
variable {J : Set I}
variable {b' w' : ℤ}
variable {A₀ A₁ C₀ C₁ : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
  {Z Z' : List I}
variable {h : v j = 1} {δ : I → F} {P₀ Q₀ P₁ : FamilyOut F I}
  {D₀ D₁ : Set (Ext F (I → F))}
variable {Q₁ : FamilyOut F I} {π π' : I → ℤ}
  {z z' : Ext F (I → F)}
variable {α β : Structure I} {r : Bool}
variable {W : List I} {K H : Form F (I → F)}
variable {C Z₀ Z₁ : Form F (I → F)} {ρ : I → I → Prop}
variable {f : Dual F (I → F)} {M₀ M₁ : (I → F) ≃ₗ[F] (I → F)}

open scoped Classical
variable {Dₐ Dᵦ : Matrix I I F} {o o' : ℕ} {Δ : Set I}

variable [DecidableEq F] {σ : Session F I} {κ : Archive F I}

def Archive.LineAt (κ : Archive F I) (Δ : Set I) (K : Form F V) (o : ℕ) :=
  ∃ (Z : List I) (f : Dual F V) (y : Option (Chosen Z) → F),
    Z.Nodup ∧ Exactly Δ {i | κ.zone o i} Z ∧ (∀ i, κ.past o i = f (axis F i)) ∧
    KernelLine (oddMatrix K Z f) y

set_option maxHeartbeats 1500000 in
theorem Kept.lineAt (c : Kept (Measured κ σ Δ) r o α π p s P₀ A₀)
    (g : FitsInside α A₀ (physical K)) (pre : Spin C₀) (co : Confined C₀ J)
    (dis : Disjoint J α.zone) (showing : κ.Shows o C₀) :
    (∀ i, o ≤ i → i < o+α.nodes → κ.LineAt Δ K i) ∧
    κ.Shows (o+α.nodes) (C₀.trans A₀) := by
  induction c generalizing C₀ J with
  | void => exact ⟨fun i e h => by simp [Structure.nodes] at h; omega,showing⟩
  | pair d y m => exact ⟨fun i e h => by simp [Structure.nodes] at h; omega,showing⟩
  | @merge idx α β π p s P₀ Q₀ A₀ R l r d ih ik =>
    have ga := l.clean.built
    have gb := r.clean.built
    obtain ⟨a,b⟩ := g.join ga.confined gb.confined d
    have left : Disjoint J α.zone := dis.mono_right Set.subset_union_left
    have right : Disjoint J β.zone := dis.mono_right Set.subset_union_right
    obtain ⟨v,t⟩ := ih a pre co left showing
    obtain ⟨w,u⟩ := ik b (pre.chain ga.operator)
      (co.join ga.confined) (Set.disjoint_union_left.mpr ⟨right,d⟩) t
    rw [Structure.nodes,← Nat.add_assoc]
    refine ⟨fun i lo hi => ?_,u⟩
    by_cases h : i < idx+α.nodes
    · exact v i lo h
    exact w i (not_lt.mp h) hi
  | @raise idx α π p s P₀ A₀ l j v h A d pos u y leg off cross small range valid req ih =>
    have a := d.clean.built
    obtain ⟨w,t⟩ := ih (g.down a cross) pre co dis showing
    have x := isolated (h:=h) u off small
    obtain ⟨b,z⟩ := req.step.old.compute a.operator a.confined co pre dis t x.remote u
    rw [Structure.nodes,← Nat.add_assoc]
    refine ⟨fun i lo hi => ?_,b⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with m|rfl
    · exact w i lo m
    obtain ⟨Z,a₁,f,line⟩ := req.fact
    let U := A₀.trans (liftAt A j v h)
    have eq := local_odd (f:=tipForm U j) (A₀:=U) (K:=K)
      (fun i e j f => g i j ⟨e,f⟩) f.exactSet
    exact ⟨Z,_,_,f.nodup,fun i => (f.exactSet i).trans
      (and_congr_left' (req.step.old.area _).symm),z,eq ▸ line⟩
  | adjust _ _ _ ih => exact ih g pre co dis showing
end Spin

end NR53.Wedge
