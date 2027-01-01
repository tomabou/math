import FastLDMI.Blocking.Pipe.Paint

/-! Surviving positions keep their old classes, with the earliest
remaining member as representative. Newly opened positions start
as separate classes. -/

namespace FastLDMI.Blocking.Route.Pipe
open LDMI Finset Matrix Arms.Dag
open scoped symmDiff Matrix
noncomputable section

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {S L P Q W U C : Finset I} {A : I → I → K} {x y z w ρ : I → K}
    {i j k a b s t q : I}
variable {D : I → I → K}
variable {B : I → I → K} {u v : I → K}
variable {T H R E V M N : Finset I} {f g p r c d : I → K}

variable {φ ψ : I → I}


def restrict (T : Finset I) (φ : I → I) (i : I) := pin (fiber T φ i) i

def renew (L T : Finset I) (φ : I → I) (i : I) :=
  if i ∈ L then restrict (L ∩ T) φ i else i

omit [Fintype I]

theorem restrict_same (v : i ∈ T) (w : j ∈ T) :
    restrict T φ i = restrict T φ j ↔ φ i = φ j := by
  have a := self_fiber (φ:=φ) v
  have b := self_fiber (φ:=φ) w
  constructor
  · intro e
    have t : φ (restrict T φ i) = φ i := (in_fiber.mp (at_pin a)).2
    have q : φ (restrict T φ j) = φ j := (in_fiber.mp (at_pin b)).2
    rw [←t,←q,e]
  intro e
  rw [restrict,restrict,fiber_same e,pin,pin,dif_pos ⟨_,b⟩,dif_pos ⟨_,b⟩]

theorem restrict_sub (v : i ∈ T) : restrict T φ i ∈ T :=
  (in_fiber.mp (at_pin (self_fiber v))).1

theorem renew_out (m : i ∈ T) (n : i ∉ L) :
    fiber T (renew L T φ) i = {i} := by
  ext j
  rw [in_fiber,mem_singleton]
  constructor
  · rintro ⟨t,q⟩
    rw [renew,renew,if_neg n] at q
    by_cases v : j ∈ L
    · rw [if_pos v] at q
      exact (n (q ▸ (mem_inter.mp
        (restrict_sub (φ:=φ) (mem_inter.mpr ⟨v,t⟩ : j ∈ L ∩ T))).1)).elim
    rwa [if_neg v] at q
  rintro rfl;exact ⟨m,rfl⟩

theorem renew_in (m : i ∈ T) (n : i ∈ L) :
    fiber T (renew L T φ) i = fiber L φ i ∩ T := by
  ext j
  rw [in_fiber,mem_inter,in_fiber]
  have r := mem_inter.mpr ⟨n,m⟩
  by_cases v : j ∈ L
  · by_cases t : j ∈ T
    · simp [renew,n,v,t,restrict_same (mem_inter.mpr ⟨v,t⟩) r]
    simp [t]
  have e : j ≠ restrict (L ∩ T) φ i := fun e => v (e.symm ▸ (mem_inter.mp
    (restrict_sub (φ:=φ) r)).1)
  simp [renew,v,n,e]

theorem renew_first (m : i ∈ T) :
    renew L T φ i ∈ fiber T (renew L T φ) i := by
  by_cases u : i ∈ L
  · rw [renew_in m u,renew,if_pos u]
    have a := in_fiber.mp (at_pin (self_fiber (φ:=φ) (mem_inter.mpr ⟨u,m⟩)))
    exact mem_inter.mpr ⟨in_fiber.mpr ⟨(mem_inter.mp a.1).1,a.2⟩,(mem_inter.mp a.1).2⟩
  rw [renew_out m u,renew,if_neg u]
  simp

theorem renew_low (m : i ∈ T) : renew L T φ i ≤ i := by
  unfold renew;split
  · exact pin_le (self_fiber (mem_inter.mpr ⟨‹_›,m⟩))
  exact le_rfl

end
end FastLDMI.Blocking.Route.Pipe
