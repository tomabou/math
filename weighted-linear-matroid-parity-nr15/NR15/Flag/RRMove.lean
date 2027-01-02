import NR15.Flag.RRPrime
import NR15.Flag.RRWalk
import NR15.Flag.RRSeal

set_option autoImplicit false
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
open Replace.Adaptive
variable [DecidableEq F] {o o' : ℕ} {Δ : Set I}
open scoped Classical
variable {σ : Session F I}


open NR15.Flag.RT
variable {rel : I → I → Prop} {S : Set I}
theorem Taped.shift_heard (c : Taped (Listening rel S (ReadyAt σ ∅)) r 0 α π p s P₀ A₀)
    (o : ∀ i, s i % 2 = 1) (leg : Legal p s A) (m : W.Nodup) (u : ∀ i ∈ W, i ∉ α.zone)
    (h₀ : P₀ w b x y) (a : w+weight p W = 0)
    (v : vac (A.C (term F W.reverse * x)) ≠ 0) (ch : Chose ∅ α.zone A₀ x)
    (start : σ.Start ∅ 0 α.zone π) :
    ∃ Z q P₁ A₁ H, Exchange α π p s P₀ A₀ A w b x Z W q P₁ A₁ H ∧
      Taped (Listening rel S (WrittenAt σ)) true 0 α (twist (Z++W) π) (twist W q) (twist (Z++W) s) P₁ A₁ ∧
      σ.Balanced 0 α.nodes α.zone q ∧ σ.Shows α.nodes A₁ := by
  have d := (root_tight (c.built.good.sound.bound h₀).1 leg a v).1
  have pre : Prior σ 0 α.zone (.refl _ _) :=
    ⟨fun z => ⟨z,fun _ => rfl⟩,⟨∅,confined_id _ _,Set.empty_disjoint _⟩,σ.first⟩
  obtain ⟨Z,q,P₁,A₁,B,E,X,f,tape,buf,showing⟩ := c.walk_heard o h₀ d ch start pre
  obtain ⟨H,b⟩ := f.exchange c.built o leg m u h₀ a v
  rw [zero_add] at buf showing
  refine ⟨Z,q,P₁,A₁,H,b,.adjust tape (odd_twist _ o) ?_,buf,showing⟩
  intro i e
  have h : i ∉ W := fun l => u i l e
  exact ⟨twist_old h,by simp [twist,h],twist_old h⟩


end Spin
end NR53.Wedge

namespace NR53.Repair.Actual.Retie
open Matrix Finset Skew Wedge Phys Front Classical
variable {F Y : Type} [Field F] {n : ℕ} {i j s : Fin n}
  {o b k m : ℕ} {K C D J : Matrix (Fin n) (Fin n) F}
  {W M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {color : Fin n → Bool} {v x : Fin n → F} {P d : Fin n → ℤ}
variable {u : Route F n Y}
open Wedge.Spin Phys.Reader Branched Phys.Reader.Collect.ByOwner
variable {X : Type} [Fintype X] {τ : Reprice.Task X n} {a : ℕ} [DecidableEq F]
  {π p σ : Fin n → ℤ} {κ : Replace.Packet F} {β : Spin.Structure (Fin n)}
  {z : Cabinet F} {T : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r : Bool} {root : Fin n → Fin n}
variable [NeZero n] {y : Refill.File F} {L : Set (Fin n)} {l : ℤ}
  {H₀ : Form F (Fin n → F)} {labels : Mem ℕ} {fees : Mem ℤ}
open Old
variable {B E A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {A H : Form F (Fin n → F)} {T₁ : FamilyOut F (Fin n)} {q : Fin n → ℤ}
  {Z : List (Fin n)} {ρ : Wedge.Spin.Session F (Fin n)}


open NR15.Flag.RT
variable {rel : Fin n → Fin n → Prop} {S : Set (Fin n)}

theorem tidy_heard (u : Taped (Listening rel S (WrittenAt ρ)) true 0 β π p σ T A₀)
    (odd : ∀ i, σ i % 2 = 1) (same : β.uniform σ) (l : Legal p σ H) :
    ∃ T₁ A₁, Kept (Listening rel S (WrittenAt ρ)) true 0 β π p σ T₁ A₁ ∧
      mat A₁ = mat A₀ ∧ forestForm (outerBlock β H) A₁ = forestForm H A₀ := by
  obtain ⟨Q,C₀,h,v⟩ := u.seal_heard odd same (inner_legal β l)
  have e (x) : (outerBlock β H).C (C₀ x) = H.C (A₀ x) := by
    rw [v,← Form.combine,partition_block]
  refine ⟨Q,C₀,h,?_,?_⟩
  · apply LinearMap.ext
    intro y
    have z := v (gen F y)
    rw [h.clean.built.axis,u.built.axis,Form.atom] at z
    simpa only [first_atom] using congrArg firstVec z
  apply Contacts.vac_unique
  intro x
  rw [← forestForm_vac _ h.clean.built.operator h.clean.built.confined.one,
    ← forestForm_vac _ u.built.operator u.built.confined.one,e]

theorem move_heard (z : Taped (Listening rel S (ReadyAt ρ ∅)) r 0 β π p (Branched.signs color) T A₀)
    (init : ρ.Start ∅ 0 β.zone π)
    (l : Legal p (Branched.signs color) A) :
    ∃ q T₁ A₁ H D, Between color p q (mat A₀) (mat A₁) D ∧
      Legal q (Branched.signs color) H ∧
      Taped (Listening rel S (WrittenAt ρ)) true 0 β π q (Branched.signs color) T₁ A₁ ∧
      forestForm H A₁ = forestForm A A₀ ∧
      ∀ i ∉ β.zone, q i = p i := by
  have nd : ([] : List (Fin n)).Nodup := List.nodup_nil
  have x : (1 : Ext F (Fin n → F)) = A₀ (Wedge.term F ([] : List (Fin n)).reverse) :=
    z.built.confined.one.symm
  obtain ⟨_,f⟩ := (z.built.reads 0 0 1).mpr ⟨[],blank_pick β,by simp [weight],by simp [weight],x⟩
  have v : vac (A.C (Wedge.term F ([] : List (Fin n)).reverse * 1)) ≠ 0 := by
    change vac (A.C (1*1)) ≠ 0
    rw [one_mul,Form.one,map_one]
    exact one_ne_zero
  obtain ⟨Z,q,T₁,A₁,H,e,d,_,_⟩ :=
    z.shift_heard (sign_odd _) l nd (by simp) f (by simp [weight]) v
      ⟨[],nd,fun i => by simp,x⟩ init
  obtain ⟨B,E,W,g,_⟩ := e.shifted
  have y : Z = [] := List.Perm.eq_nil (g.selected nd x)
  subst Z
  have h := e.legal
  rw [List.append_nil,twist_nil,twist_nil] at h
  rw [List.append_nil,twist_nil,twist_nil,twist_nil] at d
  exact ⟨_,_,_,_,_,give_part z.built g l,h,d,same_raw z.built e,g.zone⟩

/-! The normalized postorder on the ordinary pairs needs no fictitious pairs for the protected axes. -/
theorem replay_heard (h : Kept (Listening rel S (orderTag n κ).Known) r 0 β π p (Branched.signs color) T A₀)
    (size : κ.1 = β.nodes) (cost : ∀ i, π i = fees i.val)
    (same : β.uniform (Branched.signs color))
    (legal : Legal p (Branched.signs color) A) (blank : Blank β A) :
    ∃ q Q B H D, Between color p q (mat A₀) (mat B) D ∧
      Kept (Listening rel S (orderTag n (next n κ fees)).Known) true 0 β π q
        (Branched.signs color) Q B ∧
      Legal q (Branched.signs color) H ∧ Blank β H ∧
      forestForm H B = forestForm A A₀ ∧
      (∀ i ∉ β.zone, q i = p i) ∧
      Restitch.Played (orderTag n (next n κ fees)) β.zone π := by
  let z := job n κ fees
  let e : Fin n ≃ Fin z.width := Equiv.refl _
  have b : Postorder.Readable z e π ∅ (forestForm A A₀) :=
    ⟨fun i => (cost i).symm,fun _ => iff_of_false Bool.false_ne_true id,fun _ u => u.elim⟩
  have c : (z.archive e).Span 0 z.count β.zone := by
    have g := (quiet h).taped.span
    rw [zero_add,← size] at g
    exact g
  have d : z.shape.Sound := Postorder.sound c
  have f := h.prime_heard blank (b.feed d)
  obtain ⟨q,Q,B,H,D,y,l,t,m,v⟩ := move_heard f (b.initial β.zone) legal
  obtain ⟨Q',A',g,u,w⟩ := tidy_heard t (sign_odd _) same l
  refine ⟨q,Q',A',outerBlock β H,D,?_,?_,outer_legal _ l,
    out_zero _ _,w.trans m,v,?_⟩
  · rw [u];exact y
  · have gx : Kept (Listening rel S (z.next e).Known) true 0 β π q (Branched.signs color) Q' A' :=
      refine_check g (fun _ _ _ _ _ _ _ _ _ u => ⟨Postorder.Job.written u.1,u.2⟩)
    exact gx
  apply Restitch.played (quiet g) size
  intro i x
  exact (b.initial β.zone i x).trans (ite_eq_right id)

end NR53.Repair.Actual.Retie

