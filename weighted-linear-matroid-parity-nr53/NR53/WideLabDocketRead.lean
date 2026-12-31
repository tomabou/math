import NR53.WideLabTicketUnder
import NR53.WideLabPostGuide
import NR53.WideLabPackHistory

/-! Strict lower records subtract exactly the previously flipped coordinates. -/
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

section
variable (v : Amend n₀ x₁ r p e B j₁ γ base κ ω Δ x₀ D ρ π₁ H k σ ξ)

section

include v

theorem Amend.strict (l : base g₁ ≤ t) (u : t < base g₁ + (γ g₁).nodes) :
    let o := displace x₁ (κ.1+t)
    let f := ω.2.1.2 t
    o < n₀.raw.count ∧ n₀.choices o = false ∧ n₀.script.duration o = f.2.2.2.1 ∧
    ∀ Z : List (Fin m), Z.Nodup → Exactly Δ (Group m (n₀.raw.bit o)) Z →
      n₀.script.target o = f.2.2.1 - weight (ξ ∘ e) Z ∧
      n₀.grade r p o = Notice.signAt p f.1 - weight (B.side ∘ e) Z := by
  obtain ⟨a,b,c,_,d⟩ := v.base_at (mem_packet.mpr ⟨l,u.le⟩)
  have z := d.trans (decide_eq_false u.ne)
  have w : ∀ i : Fin n, Notice.signAt p i.val = B.side i := by
    intro i
    simp [v.maps.side,Notice.signAt,tones,Branched.signs,rowBits]
  dsimp only
  simp only [Notice.script,Script.target,Script.duration,Notice.grade,Notice.times,Notice.choices,
    tab_in _ _ a,Notice.test,Notice.make,b,Bool.false_or,z,c,Bool.false_eq_true,ite_false,
    Pack.Strip.key,v.maps.lower.flags,true_and]
  refine ⟨a,?_⟩
  intro Z q f
  rw [Notice.removed_eq v.listed v.asked v.maps.link v.prices q f,
      Notice.removed_eq v.listed v.asked v.maps.link w q f]
  exact ⟨rfl,rfl⟩

end

/-! Grade consistency on all uncut intervals of the merged tape. -/
section

include v

theorem Amend.regular (off : ∀ i ∉ x₀.hidden, i ∉ Δ) (a : ∀ i, i ∈ Z ↔ i ∈ Δ) :
    n₀.script.Regular (twist Z (blend e x₀ B.side (tones m r))) (n₀.grade r p) := by
  apply v.maps.toBinding.regular rfl v.maps.high v.maps.length v.maps.sync
    v.maps.axis off a
  · intro o b
    rw [v.maps.upper.count] at b
    have h : o < x₁.total := by rw [v.maps.files.total]; omega
    rw [v.maps.route,dest_at h,Pack.Strip.key,v.maps.upper.flags]
    exact (v.top b).2.2.2.2
  intro g j l t Z q d
  have z : j ∈ Agenda.packet γ base g := mem_packet.mpr ⟨l,t.le⟩
  have h : κ.1+j < x₁.total := by
    rw [v.maps.files.total]
    exact Nat.add_lt_add_left (v.maps.leg z) _
  rw [Raw.lo,v.maps.upper.count,v.maps.route,dest_at h,Pack.Strip.key,v.maps.lower.flags]
  refine ((v.strict l t).2.2.2 Z q ?_).2
  intro i
  rw [d]
  change ((n₀.raw.lower.mask j ∘ n₀.raw.old) i.val = true ∧ i ∈ Δ) ↔
    (n₀.raw.bit (displace x₁ (κ.1+j)) i.val = true ∧ i ∈ Δ)
  rw [Function.comp_apply,v.maps.link,v.maps.base_at z]

end

end

/-! The last request of each merged interval was the last of one of the two source intervals. -/
section
open Postorder.Split.Pages

theorem Within.last_row (v : Within a n r p) (w : q < a.plan.1) :
    (∃ k < a.upper.table.1, a.route.origin (tip a.plan q) = tip a.upper.table k) ∨
    (∃ k < a.lower.table.1, a.route.origin (tip a.plan q) =
      a.upper.count + tip a.lower.table k) := by
  have b := boundary_last v.high
  have d := boundary_last v.low
  obtain ⟨μ,t,k,g⟩ := v.route.mapped b d w
  have f := g.inverse (len μ.table k) le_rfl
  change a.route.origin (pt a.plan q + len μ.table k) = _ at f
  have y : pt a.plan q + len μ.table k = tip a.plan q :=
    (congrArg (pt a.plan q + ·) g.size.symm).trans (Agenda.position v.sorted.blocks w)
  rw [y] at f
  rcases g.original with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [zero_add,Agenda.position (d:=a.upper.table) (emptyKey b) g.valid] at f
    exact .inl ⟨k,g.valid,f⟩
  rw [Agenda.position (d:=a.lower.table) (emptyKey d) g.valid] at f
  exact .inr ⟨k,g.valid,f⟩

theorem Within.last_high (v : Within a n r p) (w : q < a.plan.1)
    (z : a.route.high (tip a.plan q) = true) :
    ∃ k < a.upper.table.1, a.route.origin (tip a.plan q) = tip a.upper.table k := by
  rcases v.last_row w with h|⟨k,_,u⟩
  · exact h
  simp [Layout.high,v.route.count,u] at z

theorem Within.last_low (v : Within a n r p) (w : q < a.plan.1)
    (z : a.route.high (tip a.plan q) = false) :
    ∃ k < a.lower.table.1, a.route.lowIndex (tip a.plan q) = tip a.lower.table k := by
  rcases v.last_row w with ⟨k,b,u⟩|⟨k,b,u⟩
  · simp [Layout.high,v.route.count,u,v.high.ranges.blocks.room b] at z
  exact ⟨k,b,by simp [Layout.lowIndex,v.route.count,u]⟩

/-! A single endpoint reader suffices for both the physical and full-request interpretation. -/
abbrev Stubs (F : Type) := Grid F × Mem ℕ
def Stubs.fetch (x : Stubs F) (t i : ℕ) := x.1 (x.2 t) i
def stubs (μ : Pack.Strip) (x : Grid F) : Stubs F :=
  (x,assign μ.table μ.count)
def archiveRows (n : ℕ) (ω : Replace.Packet F) : Stubs F :=
  (fun t i => if h : i < n then (orderTag n ω).past t ⟨i,h⟩ else 0,id)

theorem archiveRow (t : ℕ) (i : Fin n) :
    (archiveRows n ω).fetch t i.val = (orderTag n ω).past t i := by
  simp [archiveRows,Stubs.fetch]

structure ReadEnd (n : ℕ) (ω : Replace.Packet F) (μ : Pack.Strip) (u : Stubs F) : Prop where
  read : ∀ k < μ.table.1, ∀ i : Fin n,
    u.fetch (tip μ.table k) i.val = (orderTag n ω).past (tip μ.table k) i

theorem ReadEnd.packed
    (w : Pack.Accurate ((μ,n),μ.table,x) ω r) :
    ReadEnd n ω μ (stubs μ x) := by
  have h : Blocks μ.count μ.key μ.table := w.pieces.blocks
  constructor
  intro k b i
  change x (assign μ.table μ.count (tip μ.table k)) _ = _
  rw [Script.locate_index h b (h.lower b) (h.next b).le]
  exact w.read k b i

/-! Gather one row per terminal position. No word contains a packed mask or vector. -/
section
variable {u₂ u₃ : Stubs F}

def rise (a : Notice F) (u : Stubs F) (o i : ℕ) : F :=
  if a.raw.route.high o then u.fetch (a.raw.route.origin o) i
  else if a.raw.old i = a.desk.now (a.boss o) then 1 else 0

def descend (a : Notice F) (u : Stubs F) (o i : ℕ) : F :=
  u.fetch (a.raw.route.lowIndex o) (a.raw.old i)

def gather (a : Notice F) (d : Table) (f : Grid F) :=
  rectangle d.1 a.raw.span (fun k => f (tip d k))

def gathered (a : Notice F) (d : Table) (u v : Stubs F) :=
  (gather a d (rise a u),gather a d (descend a v))

def logical (a : Notice F) (m n : ℕ) (κ ω : Replace.Packet F) :=
  (rise a (archiveRows m κ),descend a (archiveRows n ω))

def asRead (a : Notice F) (d : Table) (u v : Stubs F) (m n : ℕ)
    (κ ω : Replace.Packet F) :=
  ∀ q < d.1, ∀ i : Fin m,
    (gathered a d u v).1 q i.val = (logical a m n κ ω).1 (tip d q) i.val ∧
     (a.raw.route.high (tip d q) = false →
       (gathered a d u v).2 q i.val = (logical a m n κ ω).2 (tip d q) i.val)

theorem System.asRead (v : System n₀.raw x₁ r p e B j₁ γ base κ ω Δ x₀ D ρ π₁)
    (u : ReadEnd m κ n₀.raw.upper u₂) (w : ReadEnd n ω n₀.raw.lower u₃) :
    asRead n₀ n₀.raw.plan u₂ u₃ m n κ ω := by
  intro q b i
  have l := i.isLt.trans_eq v.width
  simp only [gathered,gather,logical,rectangle_in _ b l,rise,descend]
  constructor
  · split
    next z =>
      obtain ⟨k,c,d⟩ := v.inside.last_high b z
      rw [d,u.read _ c i,archiveRow]
    rfl
  intro z
  obtain ⟨k,c,d⟩ := v.inside.last_low b z
  rw [d,v.link,w.read _ c (e i),archiveRow]

theorem charge_one (i j : Fin m) :
    tipForm (F:=F) (LinearEquiv.refl _ _) j (axis F i) = if i = j then 1 else 0 := by
  change ((vac (1 : Ext F (Fin m → F)))⁻¹ • firstVec (gen F (axis F i))) j = _
  rw [map_one,inv_one,one_smul,first_atom]
  by_cases a : i = j
  · simp [axis,a]
  simp [axis,a,Ne.symm a]

end

end

end NR53.Wedge.Spin.Deferred.Ledger.Masks
