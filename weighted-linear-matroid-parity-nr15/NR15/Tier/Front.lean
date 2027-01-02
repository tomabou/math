import NR15.Tier.Interaction

/-!
Incidences at the first nonzero price. Every block and every edge
has two or more incidences by the two separate cancellation laws.
-/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Active.Data
open Finset Factorization Incidence
open scoped Classical
variable {I F : Type} [DecidableEq I] [Field F] [Fintype I]

structure Front (a : Data I F) (S : Finset (Finset I)) (p : ℤ) : Prop where
  disj : ∀ c ∈ S, ∀ d ∈ S, c ≠ d → Disjoint c d
  ready : ∀ c ∈ S, a.Ready c
  nonempty : S.Nonempty
  clean : ∀ c ∈ S, a.FirstAt c p
  live : ∀ c ∈ S, ∃ e : Edge I, a.price e = p ∧ a.amount c e.1 e.2 ≠ 0
  cancel : ∀ e : Edge I, a.price e = p → ∑ c ∈ S, a.amount c e.1 e.2 = 0

abbrev event (a : Data I F) (S : Finset (Finset I)) (p : ℤ) :=
  {e : Edge I // a.price e = p ∧ ∃ c ∈ S, a.amount c e.1 e.2 ≠ 0}

def contacts (a : Data I F) {S : Finset (Finset I)} (p : ℤ) (c : ↥S) :
    Finset (a.event S p) :=
  univ.filter (fun e => a.amount c.val e.val.1 e.val.2 ≠ 0)

variable {a : Data I F} {S : Finset (Finset I)} {p : ℤ}

omit [DecidableEq I] in
theorem mem_contacts {c : ↥S} {e : a.event S p} :
    e ∈ a.contacts p c ↔ a.amount c.val e.val.1 e.val.2 ≠ 0 := by
  simp [contacts]

omit [Fintype I] in
theorem Front.any (u : a.Front S p) : Nonempty (a.event S p) := by
  obtain ⟨c,hc⟩ := u.nonempty
  obtain ⟨e,t,h⟩ := u.live c hc
  exact ⟨⟨e,t,c,hc,h⟩⟩

theorem Front.more (u : a.Front S p) (h : a.Laws) (c : ↥S) :
    2 ≤ (a.contacts p c).card := by
  obtain ⟨e,t,hc⟩ := u.live _ c.property
  obtain ⟨f,k,n,g⟩ := h.other e t hc
  apply one_lt_card.mpr
  let i : a.event S p := ⟨e,t,c.val,c.property,hc⟩
  let j : a.event S p := ⟨f,k,c.val,c.property,g⟩
  exact ⟨i,mem_contacts.mpr hc,j,mem_contacts.mpr g,fun r => n (congrArg Subtype.val r.symm)⟩

theorem Front.many (u : a.Front S p) (e : a.event S p) :
    2 ≤ (incident (a.contacts p (S := S)) e).card := by
  obtain ⟨c,hc,t⟩ := e.property.2
  obtain ⟨d,hd,n,k⟩ := collision (g := fun c => a.amount c e.val.1 e.val.2)
    (u.cancel e.val e.property.1) hc t
  apply one_lt_card.mpr
  exact ⟨⟨c,hc⟩,mem_filter.mpr ⟨mem_univ _,mem_contacts.mpr t⟩,
    ⟨d,hd⟩,mem_filter.mpr ⟨mem_univ _,mem_contacts.mpr k⟩,
    fun r => n (congrArg Subtype.val r.symm)⟩

theorem Front.size (u : a.Front S p) : 2 ≤ S.card := by
  obtain ⟨e⟩ := u.any
  simpa using (u.many e).trans (card_le_univ _)

theorem event_endpoint (h : a.Laws) (e : a.event S p) (b : Bool) :
    a.col (endpoint e.val b) = b := by
  obtain ⟨_,_,q⟩ := e.property.2
  cases b
  · exact (h.sides q).1
  · exact (h.sides q).2

theorem event_unique (h : a.Laws) (e f : a.event S p) (b c : Bool)
    (eq : endpoint e.val b = endpoint f.val c) : e = f := by
  obtain ⟨_,_,q⟩ := e.property.2
  obtain ⟨_,_,t⟩ := f.property.2
  exact Subtype.ext (h.edge_unique e.val f.val q t (e.property.1.trans f.property.1.symm) eq)

theorem Front.good (u : a.Front S p) (h : a.Laws) (e : a.event S p) (b : Bool) :
    endpoint e.val b ∈ a.good := by
  obtain ⟨d,hd,t⟩ := e.property.2
  have q := h.leading d e.val.1 e.val.2
    (show a.FirstAt d (a.price e.val) by rw [e.property.1]; exact u.clean _ hd) t
  cases b
  · exact q.1
  · exact q.2

theorem Front.adapt (u : a.Front S p) (h : a.Laws) (c : ↥S) :
    ∃ s f, a.Certificate c.val s ∧ Owns a.key a.col s f ∧ Value s f = a.amount c.val ∧
      ∀ e ∈ a.contacts p c, ∃ b : Bool,
      endpoint e.val b ∈ s ∧ Lead a.key (f (endpoint e.val b)).r e.val.1 ∧
        Lead a.key (f (endpoint e.val b)).c e.val.2 := by
  obtain ⟨s,t⟩ := u.ready _ c.property
  obtain ⟨f,own,r,y⟩ := t.adapt h (u.clean _ c.property)
  exact ⟨s,f,t,own,r,fun e he => y _ e.property.1 (mem_contacts.mp he)⟩

end NR15.Tier.Active.Data
