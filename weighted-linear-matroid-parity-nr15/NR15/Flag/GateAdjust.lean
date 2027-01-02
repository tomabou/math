import NR15.Flag.GateLine

/-! A dependent contact signature produces a single inherited output
column before the parent shear. The same correction works for all
legal side choices, and zero stem slope gives an earlier output. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Pf.Tag.Setting
open NR53 NR53.Wedge NR53.Skew Module NR15.Tier.Tree Finset
open scoped Classical
variable {F N C H J : Type} [Field F] [DecidableEq N] [Fintype N] [Fintype C]
  {o : C → H} {stem : H → N} {v : C → N → F}
  {start : Dual F (N → F)} {hub : N} {arm : J → N → F}
  {A : Wedge.Form F (N → F)} {U W : Submodule F (N → F)}
  {i j : J} {x y z : N → F} {b : F}

variable [Fintype H] {B : Set J} {p : H}
open Heavy

variable {D : Type} [AddCommGroup D] [Module F D]
  {c : (N → F) →ₗ[F] D}

theorem predecessor (w : c x ∈ Submodule.span F ((c ∘ arm) '' B)) :
    ∃ y ∈ Submodule.span F (arm '' B), c (x - y) = 0 := by
  have m : c x ∈ (Submodule.span F (arm '' B)).map c := by
    rw [Submodule.map_span,Set.image_image]
    exact w
  obtain ⟨y,h,e⟩ := m
  exact ⟨_,h,by rw [map_sub,e,sub_self]⟩

theorem covers.span
    (h : covers A start hub o stem v arm B U)
    (z : x ∈ Submodule.span F (arm '' B)) (a : Choice o) :
    Heavy.update A start hub (used stem v a) x ∈ U := by
  suffices s : Submodule.span F (arm '' B) ≤ U.comap
      (Heavy.update A start hub (used stem v a)) from s z
  apply Submodule.span_le.mpr
  rintro _ ⟨i,b,rfl⟩
  exact h _ b a

structure Uniform (o : C → H) (stem : H → N) (v : C → N → F)
    (start : Dual F (N → F)) (hub : N) (A : Wedge.Form F (N → F))
    (U : Submodule F (N → F)) (x q : N → F) (b : F) : Prop where
  fixed : ∀ a : Choice o, update A start hub (used stem v a) x -
    Heavy.slope A start hub (used stem v a) • (x + b • q) ∈ U

theorem Line.adjust (l : Line U arm B)
    (h : covers A start (stem p) o stem v arm B U)
    (m : Matches A start o p stem v c)
    (w : c x ∈ Submodule.span F ((c ∘ arm) '' B)) :
    ∃ b : F, Uniform o stem v start (stem p) A U x l.source b := by
  obtain ⟨y,g,z⟩ := predecessor w
  obtain ⟨t,t₀,q,q₀,f⟩ := Submodule.mem_sup.mp (l.onto g)
  obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp q₀
  refine ⟨-b,⟨?_⟩⟩
  intro a
  have d : x + (-b) • l.source = (x-y) + t := by
    rw [← f,neg_smul]
    abel
  rw [d,smul_add]
  have e := isolate A start (stem p) (used stem v a) (x-y) (m.trial _ z)
    (m.heavy _ z) (kills (m.side _ z) (m.arms _ z) a)
  rw [← e,map_sub]
  have t' := U.sub_mem (h.span g a) (U.smul_mem (Heavy.slope A start (stem p)
    (used stem v a)) t₀)
  convert t' using 1
  abel

end NR15.Flag.Pf.Tag.Setting
