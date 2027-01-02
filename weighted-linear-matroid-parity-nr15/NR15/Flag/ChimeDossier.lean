import NR15.Flag.Chime
import NR15.Root.MdFolioRecord
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 5000
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested.Cut.Chime
open NR53.Branched NR53.Branched.Refill NR53.Repair NR53.Repair.Actual
open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred
open NR53.Wedge.Spin.Deferred.Ledger NR53.Wedge.Spin.Deferred.Ledger.Columns
open NR53.Phys NR53.Phys.Bands NR53.Front
open NR15.Root NR15.Root.Weave NR15.Root.Slice NR15.Root.Tidy
open Matrix Finset Skew Module
open scoped Classical
local notation "idx" => NR53.Wedge.Spin.Deferred.Nested.Cut.Lens.rank
variable {F : Type} [Field F] [DecidableEq F] {n k l o N H b M : ℕ}
  {π π₁ τ p : Fin n → ℤ} {ρ θ : Fin n → Fin n} {χ : Fin n → Bool}
  {c d : Upper (Fin n)} {μ ν : Replace.Packet F} {f : Mem ℕ} {I : Finset ℕ}
  {m lit : Mem Bool} {i j : Fin n} {Z : Set (Fin n)} {z : Lens F} {r : Size}
  {Q : FamilyOut F (Fin n)} {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}

open NR15.Flag.Lobby NR53.Repair.Actual.Middle.Veil.Pinnacle.Express
open NR15.Root.Mid NR15.Root.Tilt Lens
variable [NeZero n] {ψ : Fin n → Bool} {w : Set (Fin n) → Bool → Prop}
  {a : ℕ} {r₀ : Option ℕ} {h : Shelf F} {p₀ : Mem ℕ} {D : Postorder.Split.Table}
  {α β : Spin.Structure (Fin n)} {l₀ : ℤ}

open NR15.Root.Cargo NR53.Wedge.Spin.Deferred.Ledger.Masks
open NR53.Wedge.Spin.Deferred.Ledger.Masks.Palette
variable {V : Type} [Fintype V] [DecidableEq V] {rel : Fin n → Fin n → Prop}
    {P : Parent F V n o rel} {start : V → ℕ} {rates : ℕ → ℕ} {entries : V → Act F n}
    {g u v : Part F n} {j₀ : V}
local notation "emb" => Function.Embedding.refl (Fin n)

open NR53.Wedge.Recover Agenda
variable {stub : TagBase F} {active : Mem Bool} {flags : Mem ℕ}
  {log : Binder F} {mask : Mem Bool} {Δ : Finset (Fin n)}
  {X₀ X₁ : Grid F} {Y : List (Fin n)} {t M₀ : ℕ}
local notation "book" => dossier n g.z u.z log stub mask

def rightTime (g u v : Part F n) (log : Binder F) (stub : TagBase F) (mask : Mem Bool)
    (k : ℕ) :=
  spanTime v.chart (displace (dossier n g.z u.z log stub mask).orders (g.chart.1+k))

variable (ans : Shown P entries t g u v start log stub mask Δ X₀ X₁ Y)
  (hot : Stowed g N H a b M) (cold : NR15.Root.Cargo.Reserve P start stub N H a b M₀ u active flags)
  (st : P.now g.shape g.owner g.fees (signs g.bits) log t entries)
local notation "out" => rightTime g u v log stub mask

theorem printed {s : Masks.Script} {G₀ : Grid F} (e : ν = s.refreshed n G₀)
    (v₀ : k < s.count) : spanTime ν k = (s.duration k).toNat := by
  have w : ν.2.1.2 k = ((s.session n G₀).address k,(fun _ => 0),s.target k,
      s.duration k,masks s.1 k) := by rw [e];exact Masks.Script.flags v₀
  rw [spanTime,w]

theorem displace_sum {files : Agenda.Files} {B : Base V n} {κ : Replace.Packet F}
    (p₁ : Paints files m lit κ μ ν B entries Δ ψ) (c : ℕ → ℕ) :
    (∑ k ∈ range ν.1, c k) = (∑ k ∈ range κ.1, c (displace files k)) +
      ∑ k ∈ range μ.1, c (displace files (κ.1+k)) := by
  rw [p₁.count]
  trans (∑ k ∈ range files.total, c (displace files k))
  · symm
    apply sum_bij (fun k _ => displace files k)
    · exact fun k h => mem_range.mpr (p₁.finite k (mem_range.mp h))
    · exact fun i r j t => p₁.single _ (mem_range.mp r) _ (mem_range.mp t)
    · intro k h
      obtain ⟨i,d,u⟩ := p₁.onto k (mem_range.mp h)
      exact ⟨i,mem_range.mpr d,u⟩
    exact fun _ _ => rfl
  rw [p₁.size,sum_range_add]

include ans in
theorem print_upper (b₀ : k < g.chart.1) :
    spanTime g.chart k = spanTime v.chart (displace (book).orders k) := by
  have h := ans.colors.top b₀
  exact (congrArg Int.toNat h.2.2.2.1).symm.trans (printed ans.reference h.1).symm

include ans in
theorem regular (b₀ : start j₀ ≤ k) (l : k < start j₀ + (P.pieces j₀).nodes) :
    (out) k = spanTime u.chart k := by
  have q : k < start j₀ + (skeleton P.pieces j₀).nodes := by
    simpa only [skeleton,shadow_nodes] using l
  have h₀ := ans.colors.toInputRules.strict b₀ q
  exact (printed ans.reference h₀.1).trans (congrArg Int.toNat h₀.2.2.1)

include ans hot cold st in
theorem refreshed_at (j : V) :
    ∃ l α, g.shape.Site l α ∧
      Ledger.Position emb P.base entries j l α g.owner g.fees (signs g.bits) ∧
      (out) (start j + (P.pieces j).nodes) = l.toNat := by
  obtain ⟨l,α,h₀,e⟩ := st.2.1.hit j
  have h₁ := hot.times (f:=u) (mask:=mask) st cold.clock _ _ h₀ j
    ((e.zone _).mp (P.base.mem j))
  have q := ans.colors.tick (δ₀:=entries) (fun _ => rfl) j
  refine ⟨l,α,h₀,e,?_⟩
  have y := (printed ans.reference q.1).trans (congrArg Int.toNat (q.2.2.2.2.trans h₁))
  simp only [skeleton,shadow_nodes] at y
  exact y

include ans hot cold in
theorem opening (x : Option ℕ) (i : Fin n) :
    amount n v.chart v.bits (tax N H x v.bits) i =
      amount n g.chart g.bits (tax N H x g.bits) i +
      ∑ k ∈ range u.chart.1,
        if i ∈ Old.area n u.chart k ∧
            tax N H x u.bits (Old.area n u.chart k) (u.bits (Old.pin n u.chart k))
          then (out) k else 0 := by
  have y := ans.colors.paint
  rw [total,total,displace_sum y]
  congr 1
  · refine sum_congr rfl ?_
    intro k h₀
    have q : Weave.Match (Bands.colors n g.lit) g.chart k v.bits v.chart
        (displace (book).orders k) := y.active _ (mem_range.mp h₀)
    rw [hot.tint] at q
    exact (taxed q (print_upper ans (mem_range.mp h₀))).symm
  refine sum_congr rfl ?_
  intro k h₀
  have q : Weave.Match (Bands.colors n u.lit) u.chart k v.bits v.chart
      (displace (book).orders (g.chart.1+k)) := y.cold _ (mem_range.mp h₀)
  rw [(Stowed.ready cold.ready).tint] at q
  unfold dueAt
  symm
  refine if_congr (and_congr (by rw [q.area];rfl) ?_) rfl rfl
  cases x with
  | none => rfl
  | some => exact charged_match q

end NR53.Wedge.Spin.Deferred.Nested.Cut.Chime
