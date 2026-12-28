import GMP.Panels.Expand
import GMP.Panels.Pivot

/-!
# Viewing a pending set inside the larger table

Only the virtual indices are pending. This extension is a proof
device for applying the same numerical pivot lemma directly to an
actual cofactor row. It requires no storage in the scalar algorithm.
-/

namespace GMP.Panels.Front

open UMP.Root

variable {R X : Type} {f : X → R} {s t : Front X}
  {a : X} {r : R} {c d : R → Bit} {u v : X → Bit}

open scoped Classical in
noncomputable def lift (s : Front X) (f : X → R) : Front R where
  keep y := decide (∃ x, f x = y ∧ s.keep x = true)
  tint y := if h : ∃ x, f x = y then f (s.tint h.choose) else y

theorem lifted : (s.lift f).keep r = true ↔ ∃ x, f x = r ∧ s.keep x = true := by
  simp [lift]

theorem lifted_keep (h : s.keep a = true) (f : X → R) : (s.lift f).keep (f a) = true :=
  lifted.mpr ⟨_,rfl,h⟩

theorem lifted_tint (one : Function.Injective f) (s : Front X) (a : X) :
    (s.lift f).tint (f a) = f (s.tint a) := by
  have h : ∃ x, f x = f a := ⟨a,rfl⟩
  simp only [lift,dite_eq_left h,one h.choose_spec]

theorem lift_refines (f : X → R) (thin : ∀ x, t.keep x = true → s.keep x = true)
    (same : t.tint = s.tint) : (s.lift f).Refines (t.lift f) := by
  constructor
  · intro x h
    obtain ⟨a,e,k⟩ := lifted.mp h
    exact lifted.mpr ⟨a,e,thin _ k⟩
  · intro a b h
    simpa only [lift,same] using h

/-- Entries need agree only on pending positions. -/
def Image (s : Front X) (f : X → R) (u : X → Bit) (c : R → Bit) : Prop :=
  ∀ a, s.keep a = true → u a = c (f a)

namespace Image

variable (one : Function.Injective f) (h : Image s f u c) (g : Image s f v d)

include h

theorem hit : s.Hit u ↔ (s.lift f).Hit c := by
  constructor
  · rintro ⟨x,k,nz⟩
    exact ⟨f x,lifted_keep k _,by rwa [← h _ k]⟩
  · rintro ⟨y,mem,nz⟩
    obtain ⟨x,rfl,k⟩ := lifted.mp mem
    exact ⟨x,k,by rwa [h _ k]⟩

include one

theorem on (a : X) : s.On u a ↔ (s.lift f).On c (f a) := by
  constructor
  · intro eq y mem ne
    obtain ⟨x,rfl,k⟩ := lifted.mp mem
    rw [lifted_tint one,eq x k (by rwa [h _ k])]
  · intro eq x k ne
    have e := eq _ (lifted_keep k _) (by rwa [← h _ k])
    rwa [lifted_tint one,one.eq_iff] at e

include g

theorem related (nz : s.Hit u) :
    Related s u v ↔ Related (s.lift f) c d := by
  constructor
  · rintro (same|⟨a,left,right⟩)
    · left
      intro y mem
      obtain ⟨x,rfl,k⟩ := lifted.mp mem
      rw [← h _ k,← g _ k,same _ k]
    · exact .inr ⟨f a,(h.on one a).mp left,(g.on one a).mp right⟩
  · rintro (same|⟨a,left,right⟩)
    · left
      intro x k
      rw [h _ k,g _ k,same _ (lifted_keep k _)]
    · obtain ⟨x,k,hn⟩ := nz
      have e := left _ (lifted_keep k _) (by rwa [← h _ k])
      rw [lifted_tint one] at e
      subst a
      exact .inr ⟨s.tint x,(h.on one _).mpr left,(g.on one _).mpr right⟩

end Image
end GMP.Panels.Front
