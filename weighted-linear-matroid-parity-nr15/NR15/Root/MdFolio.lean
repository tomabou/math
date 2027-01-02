import NR53.WideLabCartonCalls
import NR15.Root.MdModes
import NR15.Root.MdDetailed
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Ledger.Masks.Palette
open Finset Matrix Skew Postorder.Split Contacts.Remap.Runs
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n m k b t j o q i : ℕ} {p r : Mem Bool} {X Y : Type} {ι : Type*} {T U : ι → ℝ} {w : Ids}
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
open NR53.Nested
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


open Phys Reader
abbrev Folio (F : Type) :=
  ((Replace.Packet F × Replace.Packet F) × Desk F) × (Mem Bool × Mem Bool) ×
    (Mem ℤ × Mem ℤ) × (Mem Bool × Mem Bool) × Mem ℕ

namespace Folio
variable (b : Folio F)
abbrev tape := b.1.1.2
abbrev upper := b.1.1.1
abbrev desk := b.1.2
abbrev lit := b.2.1.1
abbrev cold := b.2.1.2
abbrev visible := b.2.2.1.1
abbrev prior := b.2.2.1.2
abbrev mask := b.2.2.2.1.1
abbrev hidden := b.2.2.2.1.2
abbrev lengths := b.2.2.2.2
abbrev dim := b.upper.2.1.1
abbrev width := b.tape.2.1.1
abbrev cut := b.desk.log.list
abbrev old := b.desk.log.route.2.1
abbrev current := b.desk.log.route.2.2
def orders : Agenda.Files :=
  (((b.upper.1,b.upper.2.1.2),(b.tape.1,b.tape.2.1.2)),
    b.cut,b.desk.item,b.current)
def watch := imageIds b.current b.cut
def active := enumerate b.mask b.dim
def requests := imageIds b.old b.active
def high := striped (archiveJob b.upper) b.lit (0,fun _ => 0) b.watch
def low := striped (archiveJob b.tape) b.cold b.orders.plan.ends b.requests
def raw : Raw := ((Agenda.layout b.orders,b.dim),(b.high,b.low),b.old)
def notice : Notice F :=
  (((b.raw,b.desk),b.orders.plan,b.lengths),
   (b.prior,b.active),b.hidden,b.visible,b.mask)
end Folio

variable {b₂ : Folio F}
theorem striped_fenced {z : Postorder.Job F} {u : Ids}
    (t : NR53.Names u (fun g => base g+(γ g).nodes))
    (c : ∀ g, base g+(γ g).nodes < z.count) :
    Fenced (striped z r u w) γ base := by
  intro g
  have p : pinSet u (base g+(γ g).nodes) = true := (pinSet_spec ..).mpr (t.member g)
  constructor
  · change fences z.count _ u _ = _
    simp [fences,c g,p]
  intro h
  have b := c g
  change fences z.count _ u _ = _
  rw [fences,tab_in _ _ (by omega),Nat.sub_add_cancel h,p,Bool.or_true]


section
variable {α β : Pack.Strip} {x : Agenda.Files}
theorem striped_routing (v : Source x B γ j₁ κ ω base)
    (u : Layers α m r) (w : Layers β n p)
    (f : Pegged α κ) (e : Pegged β ω)
    (q : Monitors α j₁) (z : Fenced β γ base) : Routing (Agenda.layout x) α β := by
  refine ⟨by rw [v.sizes,f.count,e.count],?_,?_,?_⟩
  · intro k h
    change k < x.total at h
    rw [dest_at h]
    exact ⟨v.bound h,v.origin_at h⟩
  · intro k h
    obtain ⟨b,t⟩ := v.inverse h
    rw [dest_at b,t]
    exact ⟨b,rfl⟩
  intro k h t
  change k < x.total at h
  have a₀ := v.total
  have g := f.count
  have m := e.count
  rw [priorBit] at t
  split at t
  next b =>
    have y : k+1 < α.count := lt_of_le_of_ne b (fun r =>
      Bool.false_ne_true (t.symm.trans (Layers.ends u k r)))
    have a : k+1 < x.total := by omega
    rw [dest_at a,dest_at h]
    exact ⟨a,v.high_step f q (by omega) t⟩
  next b =>
    have y : k-α.count+1 < β.count := lt_of_le_of_ne (by omega) (fun r =>
      Bool.false_ne_true (t.symm.trans (Layers.ends w _ r)))
    have a : k+1 < x.total := by omega
    have s := v.low_step e z (by omega) t
    rw [← Nat.add_assoc,show κ.1 + (k-α.count) = k by omega] at s
    rw [dest_at a,dest_at h]
    exact ⟨a,s⟩


end

theorem upper_watch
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

theorem lower_watch
    (s : b₂.dim = m)
    (a : ∀ i : Fin m, b₂.old i.val = (e i).val)
    (y : ∀ i : Fin m, b₂.mask i.val = true ↔ i ∈ Δ) :
    (∀ i ∈ Δ, Watch b₂.low (e i).val) ∧
    ∀ i, i < b₂.requests.1 → b₂.requests.2 i < n := by
  have l : Lists b₂.mask m b₂.active := by rw [Folio.active,s];exact enumerate_spec ..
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


theorem Folio.bound
    (s : b₂.dim = m) (d₀ : b₂.width = n)
    (v : Agenda.Source b₂.orders B γ j₁ b₂.upper b₂.tape base)
    (a : ∀ i : Fin m, b₂.old i.val = (e i).val)
    (y : ∀ i : Fin m, b₂.mask i.val = true ↔ i ∈ Δ)
    (hi : Reduce.Peel.Wide m b₂.upper)
    (lo : Reduce.Peel.Wide n b₂.tape)
    (ch : Bands.Compact m b₂.lit b₂.upper)
    (cl : Bands.Compact n b₂.cold b₂.tape)
    (d : Depth b₂.tape B γ base)
    (z : ∀ g, B.area g ⊆ Set.range e) (f : B.side = palette n b₂.cold) :
    MapSpec b₂.raw b₂.lit b₂.cold e B j₁ γ base b₂.upper b₂.tape Δ := by
  have r₁ := (upper_watch v).1
  have r₂ : Fenced b₂.low γ base :=
    striped_fenced (z:=archiveJob b₂.tape) v.record.ends (fun g => (v.ends g).1)
  have l₁ : Pegged b₂.high b₂.upper := rfl
  have l₂ : Pegged b₂.low b₂.tape := rfl
  have u : Layers b₂.high m b₂.lit := by
    rw [← s] at ch ⊢
    exact striped_ranges (v:=archiveJob b₂.upper) ch (fun i h => ((upper_watch v).2 i h).trans_eq s.symm)
  have w : Layers b₂.low n b₂.cold := by
    rw [← d₀] at cl ⊢
    exact striped_ranges (v:=archiveJob b₂.tape) cl (fun i h => ((lower_watch s a y).2 i h).trans_eq d₀.symm)
  have pass := striped_routing v u w l₁ l₂ r₁ r₂
  have width : b₂.raw.span = m := s
  refine ⟨s.symm,⟨pass,?_,w,?_⟩,a,l₁,l₂,hi,lo,z,f,r₁,(lower_watch s a y).1,d,
    fun _ r => strict_range r l₂ r₂ v⟩
  · rw [width]
    exact u
  intro i h
  rw [width] at h
  change b₂.old i < n
  rw [a ⟨i,h⟩]
  exact Fin.isLt _

theorem Folio.amended
    (v : Draft b₂.raw b₂.orders r p e B j₁ γ base
      b₂.upper b₂.tape Δ x₀ D ρ π₁)
    (h : Closing b₂.desk e B D k σ H)
    (y : ∀ i : Fin m, b₂.mask i.val = true ↔ i ∈ Δ)
    (val : ∀ i : Fin n, b₂.prior i.val = ξ i)
    (hidden : ∀ i : Fin m, b₂.hidden i.val = true ↔ i ∈ x₀.hidden)
    (vis : ∀ i : Fin m, i ∉ x₀.hidden → b₂.visible i.val = π₁ i) :
    InputRules b₂.notice b₂.orders r p e B j₁ γ base b₂.upper b₂.tape Δ
      x₀ D ρ π₁ H k σ ξ := by
  refine ⟨v,h,rfl,rfl,?_,y,val,hidden,vis⟩
  change Lists b₂.mask m (enumerate b₂.mask b₂.dim)
  rw [show b₂.dim = m from v.width.symm]
  exact enumerate_spec ..

end NR53.Wedge.Spin.Deferred.Ledger.Masks.Palette
