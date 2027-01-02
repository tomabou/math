import NR15.Tier.RealTerm
import NR15.Tier.Ticket
import NR15.Tier.Represented

/-! Weighted bases on actual star choices. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Builder
open NR53 Skew Wedge Matrix Ordinary Finset Sum
open scoped Classical
variable {F W : Type} [Field F] {x : Input F} {leg : Y x → B x ⊕ W}

def axesList (leg : Y x → B x ⊕ W) : List (Fin (count x)) → List (B x ⊕ W)
  | [] => []
  | j::t => leg (j,false) :: leg (j,true) :: axesList leg t

omit [Field F] in
theorem mem_axesList (leg : Y x → B x ⊕ W) (l : List (Fin (count x))) (k : B x ⊕ W) :
    k ∈ axesList leg l ↔ ∃ i ∈ l, ∃ b, leg (i,b) = k := by
  induction l with
  | nil => simp [axesList]
  | cons j t ih =>
    rw [axesList,List.mem_cons,List.mem_cons,ih]
    constructor
    · rintro (e|e|⟨i,h,b,e⟩)
      · exact ⟨j,List.mem_cons_self,false,e.symm⟩
      · exact ⟨j,List.mem_cons_self,true,e.symm⟩
      exact ⟨i,List.mem_cons_of_mem _ h,b,e⟩
    · rintro ⟨i,h,b,e⟩
      rcases List.mem_cons.mp h with rfl|h
      · cases b
        · exact Or.inl e.symm
        · exact Or.inr (Or.inl e.symm)
      exact Or.inr (Or.inr ⟨i,h,b,e⟩)

omit [Field F] in
theorem Compatible.nodup {A : Ticket x} (h : Compatible leg A)
    {l : List (Fin (count x))} (d : l.Nodup) (m : ∀ i ∈ l, i ∈ A) :
    (axesList leg l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons j t ih =>
    obtain ⟨p,q⟩ := List.nodup_cons.mp d
    have r (i) (s : i ∈ t) := m i (List.mem_cons_of_mem _ s)
    have g := m j List.mem_cons_self
    have u (b : Bool) : leg (j,b) ∉ axesList leg t := by
      rw [mem_axesList]
      rintro ⟨i,h',c,e⟩
      exact p ((h i (r _ h') j g c b e).1 ▸ h')
    have v : leg (j,false) ≠ leg (j,true) := fun e => Bool.false_ne_true
      (h j g j g _ _ e).2
    rw [axesList,List.nodup_cons,List.nodup_cons,List.mem_cons]
    exact ⟨not_or.mpr ⟨v,u false⟩,u true,ih q r⟩

abbrev Allowed (leg : Y x → B x ⊕ W) := {A : Ticket x // Compatible leg A}

def lifted (leg : Y x → B x ⊕ W) (a : Allowed leg) : Labels x := ticket leg a.val

def valueOf (leg : Y x → B x ⊕ W) (a : Allowed leg) := points x a.val

variable [Fintype W] [DecidableEq W] {K : Matrix (B x) W F} {f : B x ⊕ W → F}

def answer (K : Matrix (B x) W F) (f : B x ⊕ W → F)
    (leg : Y x → B x ⊕ W) (a : Allowed leg) :=
  response (dotProductEquiv F _ f)
    ((matrixForm (bipartite_alt K)).C (term F (axesList leg a.val.toList)))

omit [Fintype W] [DecidableEq W] in
theorem lifted_value (a : Allowed leg) : valueOf leg a = score x (lifted leg a) := by
  rw [score_eq,lifted,picks_ticket]
  rfl

theorem lifted_answer (mono : MonoTrial (white x) f) (a : Allowed leg) :
    ∃ t : F, t ≠ 0 ∧ wanted K f leg (lifted leg a) = t • answer K f leg a := by
  refine wanted_term K _ (legal_ticket a.property) mono
    (a.property.nodup a.val.nodup_toList (fun _ => mem_toList.mp)) ?_
  intro i
  rw [mem_axesList,← names_eq,picks_ticket]
  simp [names]

variable {L : Type} {labels : L → Labels x}

theorem actual (h : Tiers F (wanted K f leg) (score x) labels) (i : L) :
    Legal (labels i) leg := by
  by_contra e
  exact h.independent.ne_zero i (wanted_invalid _ e)

def chooseTicket (h : Tiers F (wanted K f leg) (score x) labels) (i : L) : Allowed leg :=
  ⟨picks (labels i),((legal_iff _).mp (actual h i)).1⟩

theorem ticket_tiers (h : Tiers F (wanted K f leg) (score x) labels)
    (mono : MonoTrial (white x) f) :
    Tiers F (answer K f leg) (valueOf leg) (chooseTicket h) :=
  h.replace (lifted leg) _ (fun i => ticket_legal (actual h i))
    (lifted_answer mono) lifted_value

end NR15.Tier.Builder
