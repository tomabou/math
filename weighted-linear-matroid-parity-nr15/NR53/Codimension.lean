import NR53.PortSpec

/-! P.8. An upper certificate for every admissible selection.
The local equation may depend on the selection. Contacts are tested
only on the original coordinates, after zero extension. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Skew.Hubs
open Matrix Finset Classical

section
variable {F I U H G : Type} [Field F] [Fintype I] [DecidableEq I]
  {D : Family F I U} (R : Hubs D H)

structure Envelope (G : Type) where
  owner : H → G
  live : G → Prop
  space : G → (I → F) → Prop
  source : ∀ g x, space g x → D.c ⬝ᵥ x = 0
  cross : ∀ g, live g → ∀ l, g ≠ l → ∀ x, space g x → ∀ y, space l y →
    x ⬝ᵥ D.B *ᵥ y = 0
  codim : ∀ T, Function.Injective (R.port T) → ∀ g, ∃ r : Ports T → F,
    (∀ i, owner (R.ofAxis (R.port T i)) ≠ g → r i = 0) ∧ (r ≠ 0 → live g) ∧
    ∀ x : Ports T → F, (∀ i, owner (R.ofAxis (R.port T i)) ≠ g → x i = 0) →
      r ⬝ᵥ x = 0 → space g (embed (R.port T) x)

namespace Envelope
variable [Fintype G] {R} (E : R.Envelope G) {z x : I → F}

theorem blocks {T : Finset U}
    (h : ∀ g, E.live g → ∀ x, E.space g x → z ⬝ᵥ x = 0) : ¬R.success z T := by
  intro a
  choose r s l w using E.codim T a.inj
  let P : Panels F (Ports T) G := ⟨fun i => E.owner (R.ofAxis (R.port T i)),r,s⟩
  have e : P.EvenGroups := fun g => R.port_even T E.owner g
  have v (g) (x) (p : P.Local g x) : E.space g (embed (R.port T) x) :=
    w _ _ p.1 p.2
  refine P.upper (D.form.pull (R.port T)) e (c := D.c ∘ R.port T)
    (z := z ∘ R.port T) ?_ ?_ ?_ a
  · intro g x p
    rw [← dot_embed]; exact E.source _ _ (v _ _ p)
  · intro g b x p
    rw [← dot_embed]; exact h _ (l g b) _ (v _ _ p)
  · intro g b k n x p y q
    rw [← embed_pair]
    exact E.cross _ (l g b) _ n _ (v _ _ p) _ (v _ _ q)

variable [Fintype U]

theorem test (a : x ∈ R.W univ D.c)
    (p : ∀ g, E.live g → ∀ y, E.space g y → z ⬝ᵥ y = 0) : z ⬝ᵥ x = 0 :=
  a z (fun _ _ => E.blocks p)

end Envelope

end

/-! Both types used by the search give an upper certificate:
a hyperplane, or the hub alone in a single part. -/
section
variable {F I U H G : Type} [Field F] [Fintype I] [DecidableEq I]
  {D : Family F I U} {R : Hubs D H} {T : Finset U} {μ : H → G}
  {g : G} {v : (I → F) → Prop}

def On (R : Hubs D H) (μ : H → G) (g : G) (x : I → F) :=
  ∀ i, μ (R.ofAxis i) ≠ g → x i = 0

def Thin (R : Hubs D H) (μ : H → G) (g : G) (v : (I → F) → Prop) :=
  (∃ f : I → F, ∀ x, R.On μ g x → f ⬝ᵥ x = 0 → v x) ∨
  (∃ k : H, (∀ l, μ l = g → l = k) ∧ ∀ a : F, v (a • axis F (R.hub k)))

theorem lift_hub (h : Function.Injective (R.port T)) {k : H}
    (p : ∀ l, μ l = g → l = k)
    (a : ∀ b : F, v (b • axis F (R.hub k))) :
    ∃ r : Ports T → F, (∀ i, μ (R.ofAxis (R.port T i)) ≠ g → r i = 0) ∧
      ∀ x : Ports T → F, (∀ i, μ (R.ofAxis (R.port T i)) ≠ g → x i = 0) →
        r ⬝ᵥ x = 0 → v (embed (R.port T) x) := by
  by_cases e : ∃ j : ↥T, μ (R.tag j) = g
  · obtain ⟨j,d⟩ := e
    refine ⟨axis F (j,false),?_,?_⟩
    · intro i b
      exact Pi.single_eq_of_ne (show i ≠ (j,false) by rintro rfl; rw [port_tag] at b; exact b d) _
    intro x u c
    rw [axis_dot] at c
    have m : embed (R.port T) x = x (j,true) • axis F (R.hub k) := by
      rw [embed,sum_eq_single (j,true)]
      · change _ • axis F (R.hub (R.tag j)) = _
        rw [p _ d]
      · rintro ⟨i,b⟩ _ w
        by_cases y : μ (R.tag i) = g
        · have r : i = j := distinct_tag h ((p _ y).trans (p _ d).symm)
          subst i
          cases b
          · rw [c,zero_smul]
          · exact (w rfl).elim
        · rw [u _ (by rw [port_tag]; exact y),zero_smul]
      · simp
    rw [m]; exact a _
  · refine ⟨0,fun _ _ => rfl,?_⟩
    intro x u _
    have m : x = 0 := funext fun i => u _ (by rw [port_tag]; exact fun y => e ⟨_,y⟩)
    simpa [m,embed] using a 0

theorem Thin.equation (h : Function.Injective (R.port T)) (b : R.Thin μ g v) :
    ∃ r : Ports T → F, (∀ i, μ (R.ofAxis (R.port T i)) ≠ g → r i = 0) ∧
      ∀ x : Ports T → F, (∀ i, μ (R.ofAxis (R.port T i)) ≠ g → x i = 0) →
        r ⬝ᵥ x = 0 → v (embed (R.port T) x) := by
  rcases b with ⟨f,d⟩|⟨k,p,a⟩
  · let r (i : Ports T) := if μ (R.ofAxis (R.port T i)) = g then f (R.port T i) else 0
    refine ⟨r,fun i u => ite_eq_right u,?_⟩
    intro x u l
    apply d _ (embed_region u)
    rw [dot_embed,← l]
    apply sum_congr rfl
    intro i _
    by_cases q : μ (R.ofAxis (R.port T i)) = g
    · simp [r,q]
    · simp [u _ q]
  · exact lift_hub h p a

def envelope (R : Hubs D H) (μ : H → G) (live : G → Prop) (V : G → (I → F) → Prop)
    (s : ∀ g x, V g x → D.c ⬝ᵥ x = 0)
    (c : ∀ g, live g → ∀ l, g ≠ l → ∀ x, V g x → ∀ y, V l y → x ⬝ᵥ D.B *ᵥ y = 0)
    (a : ∀ g, live g → R.Thin μ g (V g)) (b : ∀ g, ¬live g → ∀ x, R.On μ g x → V g x) :
    R.Envelope G where
  owner := μ
  live := live
  space := V
  source := s
  cross := c
  codim := by
    intro T h g
    by_cases e : live g
    · obtain ⟨r,d,l⟩ := (a g e).equation h
      exact ⟨r,d,fun _ => e,l⟩
    · exact ⟨0,fun _ _ => rfl,fun n => (n rfl).elim,fun _ h _ => b g e _ (embed_region h)⟩

end

end NR53.Skew.Hubs
