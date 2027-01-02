import NR53.WideLabCartonOrder
import NR53.WideLabTrialBorders
import NR53.WideLabQuireFlat
import NR53.WideLabAgendaOrder
import NR53.WideLabPackHigh
import NR53.WideLabColumnsDoors

/-! The lower metadata recover the unique inclusive span of each real branch from its owner. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Ledger.Masks
open Finset Matrix Skew Postorder.Split Contacts.Remap.Runs
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n m k b t j o p r q i : ℕ} {X Y : Type} {ι : Type*} {T U : ι → ℝ} {w : Ids}
  {f : Mem ℕ} {g : Mem Bool} {d : Table}
local notation "pt" => Postorder.Split.cut
variable {z : Sheet}
variable {a₀ : Raw}
open Agenda Pack
open Replace.Adaptive
variable {s : Script} {x y : Grid F}
variable {a : Raw} {F₀ : Mem (ℤ × ℤ)} {prices : Mem ℤ}
  {τ : Mem ℤ} {χ : Fin m → ℤ} {g₀ : Mem ℤ}
  {μ : Pack.Strip} {u : Mem ℕ} {δ : ℝ}
variable {Δ : Set (Fin m)} {e : Fin m ↪ Fin n} {idx : Mem ℕ} {κ ω : Replace.Packet F}
  {ξ : Fin n → ℤ} {Z : List (Fin m)} {A : Set (Fin n)} {x₀ : Upper (Fin m)}
  {V : Type} [Fintype V] [DecidableEq V] {j₁ : V → Fin m} {B : Base V n}
variable {κ₁ : Archive F (Fin m)} {κ₀ : Archive F (Fin n)}
  {α : Spin.Structure (Fin m)} {z₂ : ℤ} {ρ : Fin m → Fin m}
  {D : V → Act F n} {π₁ : Fin m → ℤ}
open Columns
variable {γ : V → Spin.Structure (Fin n)} {base : V → ℕ}
  {x₁ : Agenda.Files} {W : V → ℤ}
variable {g₁ g₂ : V} {h₁ : ℕ}
open Nested
variable {z₀ : Grid Bool} {h : Mem Bool} {z₁ : Grove}
variable {u₀ u₁ : Assay F} {Λ : Set (Fin m)} {Z₁ : List (Fin n)}
  {A₁ : Form F (Fin n → F)} {f₁ : Module.Dual F (Fin n → F)}
variable {v₀ v₁ : Extension F}
variable {c₀ c₁ : Call F} {ε : Fin m ↪ Fin t}
open Circuit
variable {l₀ l₁ : List V} {Z₀ : List (Fin m)}
  {H H₀ : Form F (Fin m → F)} {G : Form F (Fin (Ledger.span n) → F)}
  {U₁ : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {f₀ : Module.Dual F (Fin m → F)}
variable {w₁ d₁ t₁ : ℤ}
open Branched
variable {d₀ : Desk F} {a₁ : Agenda.Plan} {σ : Fin m → Bool}
  {p₁ : ℕ} {τ₀ : Fin n → Fin p₁ → Prop} {P : V → Recover.Tagged F (Fin n) (Fin p₁)}
  {Γ : V → Spin.Structure (Fin m)} {δ₀ : V → Act F m}
  {U₀ : V → Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
variable {n₀ : Notice F}
open Postorder.Split.Pages
variable {u₂ u₃ : Stubs F}
variable {rol : ℕ → Grid F → Grid F}
  {A₀ : Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
  {C : Matrix (Fin n) (Fin n) F}
variable {r₀ : Bool} {χ₁ τ₁ : Fin m → ℤ} {Q : FamilyOut F (Fin m)}
    {X₁ : Upper (Fin m)} {β : Spin.Structure (Fin m)}
open Branched.Rescan.Period Phys Reader Front
variable {x₂ : Cabinet F} {a₂ : Tables} {b₀ : Flip.Board F} {y₁ : Bound.Reentry F}
  {o₁ : Mem Bool × Ledger.Output F} {u₄ : Ids}
variable {b₂ : Carton F}

section
variable {root : Fin n → Fin n}

theorem Carton.manifest
    (v : Shelves B C root ξ τ₀ P γ U₁ (orderTag n b₂.tape) base)
    (h : ∀ g, Collect.Limits (orderTag n b₂.tape) (base g) (base g+(γ g).nodes)
      (B.area g))
    (u : SoundRows (Hidden.area n b₂.tables) b₂.tape)
    (a : ∀ g, ∀ i : Fin n, b₂.desk.item i.val = B.rank g ↔ i ∈ B.area g)
    (w : ∀ i ∈ Hidden.area n b₂.tables, ∃ g, i ∈ B.area g)
    (t : Stored b₂.desk.log e B D k)
    (z : ∀ g, B.axis g = e (j₁ g)) :
    Agenda.Source b₂.orders B γ j₁ b₂.upper.source.tape b₂.tape base := by
  refine ⟨rfl,rfl,t.roots,?_,?_,?_⟩
  · intro g
    change b₂.current (B.axis g).val = _
    rw [z]
    exact t.link.pos _
  · refine v.ends h a ?_
    intro i hi
    obtain ⟨_,_,j,_,x,y⟩ := u i hi
    exact ⟨j,x,y⟩
  intro i hi
  obtain ⟨_,_,j,m,x,_⟩ := u i hi
  obtain ⟨g,f⟩ := w j m
  exact ⟨g,by rw [x];exact (a g _).mpr f⟩

theorem depth_of_cards
    (v : Shelves B C root ξ τ₀ P γ U₁ (orderTag n ω) base) :
    Depth ω B γ base := by
  intro g i hi hx j y
  exact (v.inside g).inside i hi hx j y

end

/-! Each upper cut and each lower changed coordinate is a watch, and every watch is in range. -/
theorem guard_width (z : Roll.Layer F) (ω : Replace.Packet F) (t : ℕ) :
    (Collect.walk t z ω).1.2.1.1 = ω.2.1.1 := by
  induction t generalizing z ω with
  | zero => rfl
  | succ t ih =>
    cases h : Roll.pending z
    · rw [Collect.done h]
    rw [Collect.step h]
    dsimp only
    rw [ih]
    exact ih _ _

theorem high_watches
    (v : Agenda.Source b₂.orders B γ j₁ κ ω base) :
    Monitors b₂.high j₁ ∧ ∀ i, i < b₂.watch.1 → b₂.watch.2 i < m := by
  constructor
  · intro g
    obtain ⟨i,h,p⟩ := v.names.member g
    refine ⟨i,h,?_⟩
    change tab 0 b₂.cut.1 (fun k => b₂.current (b₂.cut.2 k)) i = _
    change i < b₂.cut.1 at h
    rw [tab_in _ _ h,show b₂.cut.2 i = B.rank g from p]
    exact v.current g
  intro i h
  obtain ⟨g,p⟩ := v.names.get i h
  change tab 0 b₂.cut.1 (fun k => b₂.current (b₂.cut.2 k)) i < m
  change i < b₂.cut.1 at h
  rw [tab_in _ _ h,← show B.rank g = b₂.cut.2 i from p]
  rw [show b₂.current (B.rank g) = (j₁ g).val from v.current g]
  exact (j₁ g).isLt

theorem low_watches
    (s : b₂.dim = m)
    (a : ∀ i : Fin m, b₂.old i.val = (e i).val)
    (y : ∀ i : Fin m, b₂.mask i.val = true ↔ i ∈ Δ) :
    (∀ i ∈ Δ, Watch b₂.low (e i).val) ∧
    ∀ i, i < b₂.requests.1 → b₂.requests.2 i < n := by
  have l : Lists b₂.mask m b₂.active := by rw [Carton.active,s];exact enumerate_spec ..
  constructor
  · intro i h
    obtain ⟨j,u,q⟩ := l.all _ i.isLt ((y _).mpr h)
    exact ⟨j,u,by
      change tab 0 b₂.active.1 (fun k => b₂.old (b₂.active.2 k)) j = _
      rw [tab_in _ _ u,q,a]⟩
  intro i h
  change tab 0 b₂.active.1 (fun k => b₂.old (b₂.active.2 k)) i < n
  change i < b₂.active.1 at h
  rw [tab_in _ _ h,a ⟨_,(l.valid _ h).1⟩]
  exact Fin.isLt _

/-! Exact monotonicity blocks computed from both sets of metadata. -/
theorem upper_bands (s : b₂.dim = m)
    (v : Agenda.Source b₂.orders B γ j₁ κ ω base)
    (size : b₂.upper.source.count = x₀.nodes)
    (g : Refill.Fast.Good b₂.upper.source b₂.upper.ranges)
    (p : b₂.upper.source.rows ≤ m)
    (r₁ : UpperFile.Wave.KeepsRows m b₂.upper.source.rows b₂.upper.source.tape
      b₂.upper.ranges.1)
    (live : ∀ o, o < b₂.upper.source.count →
      ∃ i < b₂.upper.source.rows, (b₂.upper.source.flags o).2.2.2.2 i = true)
    (u : Columns.Carries (orderTag m b₂.upper.source.tape) 0 x₀) :
    Strata b₂.high m b₂.upper.source.rows := by
  subst m
  exact upper_ranges g p r₁ live ⟨x₀.zone,by
    rw [size]
    simpa only [zero_add] using u.span⟩ (high_watches v).2

theorem Carton.tape_size (s : b₂.width = n) : (archiveJob b₂.tape).width = n := by
  let x := Roll.layer b₂.lib
  exact (guard_width x (Collect.start x) (Roll.depth x + 1)).trans s

theorem lower_bands (s : b₂.dim = m) (w : b₂.width = n)
    (p : b₂.height ≤ n)
    (u : Bands.Compact n (lights n b₂.height) b₂.tape)
    (a : ∀ i : Fin m, b₂.old i.val = (e i).val)
    (y : ∀ i : Fin m, b₂.mask i.val = true ↔ i ∈ Δ) :
    Strata b₂.low n b₂.height := by
  have t := Carton.tape_size w
  rw [← t] at p u ⊢
  exact lower_ranges u p (fun i h => ((low_watches s a y).2 i h).trans_eq t.symm)

end NR53.Wedge.Spin.Deferred.Ledger.Masks
