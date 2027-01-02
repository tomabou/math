import NR15.Chart.Graph
import NR15.Trace.Restrict

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Chart
open NR53 Matrix Finset Skew NR53.Branched
open scoped Classical symmDiff
variable {F : Type} [Field F] {r p h n m : ℕ} {A : Mat F r p}
  {J K V : Selection p} {S T : Selection r}
  {a : Layout p S n} {b : Layout p T m}
  {B C : Matrix (Fin n) (Fin n) F} {D : Matrix (Fin m) (Fin m) F}

variable {e : Fin m → Fin n} {z : Fin m → F}

def On (a : Layout p S n) (x : Fin n → F) :=
  ∀ i, (∀ j, i ≠ a.leg j) → (∀ j, i ≠ a.unit j) → x i = 0

theorem Retains.support (t : Retains a b e) (u : On b z)
    (i : Fin n) (l : ∀ j, i ≠ a.leg j) (s : ∀ j : ↥T, i ≠ e (b.unit j)) :
    embed e z i = 0 := by
  by_cases h : ∃ k, i = e k
  · obtain ⟨k,rfl⟩ := h
    rw [embed_at t.inj]
    exact u k (fun j g => l j ((congrArg e g).trans (t.pairs j)))
      (fun j g => s j (congrArg e g))
  exact embed_out (not_exists.mp h) _

theorem Retains.live (t : Retains a b e) (u : On b z) (V : Selection p) (C : Matrix _ _ F) :
    On a (Tier.readPivot (a.used V T) C (embed e z)) := by
  intro i l s
  have h : i ∉ a.used V T := by
    rw [Layout.used,List.mem_append,a.real,a.single]
    rintro (⟨_,_,b,r⟩|⟨j,_,r⟩)
    · exact l _ r
    exact s _ r.symm
  change (if i ∈ a.used V T then _ else embed e z i) = 0
  rw [ite_eq_right h]
  exact t.support u _ l (fun j => by rw [t.stays]; exact s _)

theorem Retains.axes (t : Retains a b e) (z : Fin m → F) :
    embed e z ∘ a.leg = z ∘ b.leg := by
  funext i
  simp only [Function.comp_apply,← t.pairs,embed_at t.inj]

theorem Retains.rows (t : Retains a b e) (u : On b z) (q : Tier.Pivot B C (a.used V T)) :
    units a (B *ᵥ Tier.readPivot (a.used V T) C (embed e z)) =
      units b ((C.submatrix e e) *ᵥ z) := by
  funext i
  rw [← Trace.action_sub,units,units]
  by_cases m : i ∈ S
  · rw [dite_eq_left m,q.graph]
    by_cases d : i ∈ T
    · rw [dite_eq_left d,ite_eq_right (fun g => (unit a V T _).mp g d),
        Function.comp_apply,t.stays]
    rw [dite_eq_right d,ite_eq_left ((unit a V T _).mpr d),neg_eq_zero]
    refine t.support u _ (fun j => (a.apart _ _).symm) ?_
    intro j h
    rw [t.stays] at h
    have y : i = j.val := congrArg Subtype.val (a.inj h)
    exact d (y.symm ▸ j.property)
  rw [dite_eq_right m,dite_eq_right (fun h => m (t.old h))]

theorem Balance.pivot (h : Balance A J a B) (t : Retains a b e)
    (q : Tier.Pivot B C (a.used V T)) : Balance A (J ∆ V) b (C.submatrix e e) := by
  intro z u
  have w := h _ (t.live u V C)
  rw [pivot_coeff q,t.axes,t.rows u q] at w
  rw [← Trace.action_sub]
  have k : (C *ᵥ embed e z) ∘ a.leg = ((C *ᵥ embed e z) ∘ e) ∘ b.leg := by
    funext i
    simp only [Function.comp_apply,t.pairs]
  rwa [k,← Trace.action_sub] at w

theorem Balance.endAt {a : Layout p (∅ : Selection r) n} (h : Balance A J a B) :
    Represents A J (B.submatrix a.leg a.leg) := by
  intro x
  have u := h (embed a.leg x) (fun i l _ => embed_out l x)
  have s : units a (B *ᵥ embed a.leg x) = 0 := by ext; simp [units]
  rwa [s,add_zero,Trace.action_sub,show embed a.leg x ∘ a.leg = x from
    funext (embed_at a.pair x)] at u

end NR15.Chart
