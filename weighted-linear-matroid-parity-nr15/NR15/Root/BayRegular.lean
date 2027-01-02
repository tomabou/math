import NR15.Root.BayForce

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Bay
open NR53 NR15.Run NR15.Root.Hollow Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {I F : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {K B : Matrix I I F} {P V R : Finset ℕ} {A C : Columns F} {a b c d : Col F}
    {p : ℕ → I} {f v : ℕ → I → F} {D Y : ℕ → Finset I} {t : Bool → I}
    {S T U Q : Finset I} {i j k : ℕ} {l m : I} {α β : Bool}
    {x y z g : I → F}

variable (w : Plan K P V D p f t) (q : Chosen K P V D Y)


include w q

theorem Plan.supply (r : Rays K P V Y f v) :
    ∀ z, ∃ x, On (whole P Y t) x ∧ mark (stamp P Y f) x = z := by
  apply mark_onto
  intro i
  have e : ∃ y, On (Y i.val) y ∧ f i.val ⬝ᵥ y ≠ 0 := by
    by_cases p₀ : i.val ∈ V
    · have t₀ := mem_inter.mpr ⟨i.property,p₀⟩
      obtain ⟨y,b,u⟩ := (r _ t₀).witness (q.flat _ t₀)
      exact ⟨y,b.1,u⟩
    have j := mem_sdiff.mpr ⟨i.property,p₀⟩
    refine ⟨axis F (p i.val),?_,by rw [dot_axis,w.norm i.property]; exact one_ne_zero⟩
    rw [q.source _ j]
    exact (w.endAt _ i.property).on
  obtain ⟨y,h,u⟩ := e
  exact ⟨y,h.mono (sub_whole i.property),(trim_fst h _).trans_ne u,fun k n =>
    zero_disjoint (trim_on _ _) h (w.away q k.property i.property (fun g => n (Subtype.ext g)))⟩

theorem Plan.line (r : Rays K P V Y f v) :
    ∀ j, Ray K (inputs P V Y t j) (sense P V f j) (shaft P V v t j) := by
  rintro (j|α)
  · exact r _ j.property
  exact unit_ray w.alt _

theorem Plan.flat :
    ∀ j, Flat K (inputs P V Y t j) ∨ UnitTip (inputs P V Y t j) (sense P V f j) := by
  rintro (j|α)
  · exact .inl (q.flat _ j.property)
  exact .inr ⟨card_singleton _,rfl⟩

theorem Plan.regular (r : Rays K P V Y f v) (z : Display K P V p v t A a b)
    (h : Pair V A a b P) : Nonsingular K (whole P Y t) :=
  (w.pile q r.atSlot z).regular (pair_table h) (w.supply q r)
    (fun _ y => (w.rooms q).span w.alt (w.line q r) (w.flat q) y)

theorem Plan.screen (r : Rays K P V Y f v) (z : Display K P V p v t A a b)
    (h : Pair V A a b P) (d : Flush K (whole P Y t) B S) :
    Screen K (whole P Y t) B S (inputs P V Y t) (sense P V f) (stamp P Y f)
      (shaft P V v t) (table P V A a b) :=
  ⟨d,w.pile q r.atSlot z,w.rooms q,pair_table h,w.line q r,w.flat q⟩

end NR15.Root.Bay
