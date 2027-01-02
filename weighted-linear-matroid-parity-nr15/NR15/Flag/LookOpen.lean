import NR15.Flag.LookLit
import NR15.Root.MdFolioCharge
import NR15.Root.MdFolioNext
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 5000
noncomputable section
namespace NR15.Flag.Lookahead
open NR53 NR53.Branched NR53.Branched.Refill NR53.Repair NR53.Repair.Actual
open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred
open NR53.Wedge.Spin.Deferred.Nested
open NR53.Wedge.Spin.Deferred.Ledger NR53.Wedge.Spin.Deferred.Ledger.Columns
open NR53.Phys NR53.Phys.Bands NR53.Front
open NR15.Root NR15.Root.Weave NR15.Root.Slice NR15.Root.Tidy
open Matrix Finset Skew Module
open scoped Classical symmDiff
open NR15.Flag.Tail NR15.Marks NR15.Root.Solo.Relaunch
open NR15.Flag.Lobby NR53.Repair.Actual.Middle.Veil Pinnacle.Express
open NR15.Root.Mid NR15.Root.Tilt
open NR15.Root.Cargo NR53.Wedge.Spin.Deferred.Ledger.Masks
open NR53.Wedge.Spin.Deferred.Ledger.Masks.Palette
open NR53.Wedge.Recover Agenda
variable {F : Type} [Field F] [DecidableEq F] {n k l o N H b M : ℕ}
  {c d : Upper (Fin n)} {μ ν : Replace.Packet F}
  {i j : Fin n} {L Λ Ξ : Set (Fin n)} {gate gate₀ : Set (Fin n) → Prop}
  {x x' a : ℕ} {g u v : Part F n}
  {p r : ℕ} {S S₀ : Selection r} {sub : S ⊆ S₀}
  {t₀ : Reprice.Task (Ordinary.Name p S₀) n}
  {leg : Layout p S n} {J K X Z Y : Selection p}
  {z m y j' : Mem Bool} {e : Fin n ≃ Fin n}

variable [NeZero n] {V : Type} [Fintype V] [DecidableEq V] {rel : Fin n → Fin n → Prop}
    {P : Parent F V n o rel} {start : V → ℕ} {rates : ℕ → ℕ} {entries : V → Act F n}
    {stub : TagBase F} {active : Mem Bool} {flags : Mem ℕ}
    {log : Binder F} {mask : Mem Bool} {Δ : Finset (Fin n)}
    {X₀ X₁ : Grid F} {W : List (Fin n)} {t M₀ : ℕ}

abbrev voice (x : ℕ) (P : Parent F V n o rel) (N H : ℕ) (g : Part F n) :=
  sweepGate P.pieces g.shape.hidden (Pinnacle.skip N H x g.bits g.shape)

abbrev Heard (N H x : ℕ) (P : Parent F V n o rel) (leg : Layout p S n)
    (g v : Part F n) (X J : Selection p) (Δ : Finset (Fin n)) :=
  v.Echo (fun L => voice x P N H g L ∧ Disjoint L v.shape.hidden) (axes leg X J ∪ Δ)

variable (ans : Shown P entries t g u v start log stub mask Δ X₀ X₁ W)
  (hot : Stowed g N H a b M)
  (cold : NR15.Root.Cargo.Reserve P start stub N H a b M₀ u active flags)
  (st : P.now g.shape g.owner g.fees (signs g.bits) log t entries)

include st in
theorem Lit.guard (lit : Lit N H x leg g X J) (q : Claim P entries start g u mask Δ) :
    Guards P.pieces (Pinnacle.skip N H x g.bits g.shape) (voice x P N H g)
      (axes leg X J) Δ (axes leg X J ∪ Δ) := by
  apply sweepGate_guard _ lit.disjoint (q.hidden st)
  intro i
  simp only [st.2.1.hidden,P.data.zone]
  rfl

include ans

theorem Lit.stable (lit : Lit N H x leg g X J)
    (s : Space leg v.shape) (eq : Y = J ∆ Nested.project leg v.shape W) :
    Stable X J Y ∧ Visible leg v.shape X Y := by
  refine lit.visible.open_more ?_ s ans.built.tape.clean.build.separate ans.change ?_ ?_ eq
  · intro i q
    exact ⟨ans.zones ▸ q.1,mt (fun h => ans.lower_hidden h) q.2⟩
  · intro i h
    rw [← ans.zones]
    exact g.shape.hidden_subset (ans.colors.source _ ((ans.sizes i).mp h))
  exact fun i h => ans.colors.source _ ((ans.sizes i).mp h)

theorem Lit.agree (lit : Lit N H x leg g X J)
    (s : Space leg v.shape) (eq : Y = J ∆ Nested.project leg v.shape W)
    (i : Fin n) (w : i ∉ v.shape.hidden) :
    i ∈ axes leg X J ∪ (Δ : Set (Fin n)) ↔ i ∈ axes leg X Y := by
  have st₁ := (lit.stable ans s eq).1
  have m (j : Fin n) (h : j ∈ W) : j ∈ v.shape.zone := by
    rw [← ans.zones]
    exact g.shape.hidden_subset (ans.colors.source _ ((ans.sizes j).mp h))
  have note := s.visible ans.built.tape.clean.build.separate ans.change m
  have r : X ∆ Y = X ∆ J ∪ Nested.project leg v.shape W := by
    rw [←change_eq,st₁.split,change_eq,undo eq]
  unfold NR15.Marks.axes
  rw [r]
  constructor
  · rintro (⟨j,h,b,rfl⟩|d)
    · exact ⟨j,mem_union_left _ h,b,rfl⟩
    have y := (ans.sizes i).mpr d
    have z := m _ y
    rw [s.cover] at z
    obtain ⟨⟨j,b⟩,rfl⟩ := z
    exact ⟨j,mem_union_right _ ((note j b).mpr ⟨y,w⟩),b,rfl⟩
  rintro ⟨j,h,b,rfl⟩
  rcases mem_union.mp h with q|q
  · exact .inl ⟨j,q,b,rfl⟩
  exact .inr ((ans.sizes _).mp ((note j b).mp q).1)

end NR15.Flag.Lookahead

