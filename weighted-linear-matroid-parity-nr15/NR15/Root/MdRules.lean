import NR15.Root.MdFusion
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

structure InputRules (n₀ : Notice F) (x₁ : Agenda.Files) (r p : Mem Bool) (e : Fin m ↪ Fin n)
    (B : Base V n) (j₁ : V → Fin m) (γ : V → Spin.Structure (Fin n))
    (base : V → ℕ) (κ ω : Replace.Packet F) (Δ : Set (Fin m))
    (x₀ : Upper (Fin m)) (D : V → Act F n) (ρ : Fin m → Fin m)
    (π₁ : Fin m → ℤ) (H : Form F (Fin m → F)) (k : ℕ) (σ : Fin m → Bool)
    (ξ : Fin n → ℤ) : Prop where
  maps : Draft n₀.raw x₁ r p e B j₁ γ base κ ω Δ x₀ D ρ π₁
  close : Closing n₀.desk e B D k σ H
  headers : n₀.plan = x₁.plan
  party : n₀.desk.item = x₁.party
  listed : Lists n₀.mask m n₀.active
  asked : ∀ i : Fin m, n₀.mask i.val = true ↔ i ∈ Δ
  prices : ∀ i : Fin n, n₀.prior i.val = ξ i
  hides : ∀ i : Fin m, n₀.hidden i.val = true ↔ i ∈ x₀.hidden
  rates : ∀ i : Fin m, i ∉ x₀.hidden → n₀.visible i.val = π₁ i

/-! Compute each subtracted price as a sum over the selected axes in that record. -/
section
variable {n₀ : Notice F}

/-! Unchanged upper prices, times and signed row labels. -/
section
variable (v : InputRules n₀ x₁ r p e B j₁ γ base κ ω Δ x₀ D ρ π₁ H k σ ξ)

section

include v

theorem InputRules.top (b : o < κ.1) :
    let t := displace x₁ o
    let f := κ.2.1.2 o
    t < n₀.raw.count ∧ n₀.choices t = true ∧ n₀.script.target t = f.2.2.1 ∧
    n₀.script.duration t = f.2.2.2.1 ∧ agreement n₀ r p t = colorAt r f.1 := by
  have h : o < x₁.total := by rw [v.maps.files.total];omega
  have l : displace x₁ o < n₀.raw.count :=
    by rw [v.maps.total]; exact v.maps.files.bound h
  have d : n₀.raw.route.origin (displace x₁ o) = o := by
    rw [v.maps.route,v.maps.files.origin_at h]
  have z : n₀.raw.route.high (displace x₁ o) = true := by
    rw [Layout.high,d,v.maps.route,v.maps.files.sizes]
    exact decide_eq_true b
  dsimp only
  simp only [Notice.script,Script.target,Script.duration,agreement,Notice.times,Notice.choices,
    tab_in _ _ l,Notice.test,Notice.make,z,d,Pack.Strip.key,v.maps.upper.flags,ite_true,
    Bool.true_or,true_and,l]

theorem InputRules.start :
    (n₀.script.session m x).Start Δ 0 Λ (blend e x₀ ξ π₁) := by
  intro i _
  change tab 0 n₀.raw.span n₀.initial i.val = _
  rw [tab_in _ _ (i.isLt.trans_eq v.maps.width),Notice.initial,v.maps.link,v.prices]
  by_cases a : i ∈ x₀.hidden
  · simp [v.hides,v.asked,a,blend]
  simp [v.hides,v.asked,a,blend,v.rates i a]

end

/-! Every lower address is classified by its own cut endpoint. -/
section

include v

theorem InputRules.base_at (b : t ∈ Agenda.packet γ base g₁) :
    let u := displace x₁ (κ.1+t)
    u < n₀.raw.count ∧ n₀.raw.route.high u = false ∧ n₀.raw.route.lowIndex u = t ∧
    n₀.boss u = B.rank g₁ ∧ n₀.root u = decide (t = base g₁+(γ g₁).nodes) := by
  have h : κ.1+t < x₁.total := by
    rw [v.maps.files.total]; exact Nat.add_lt_add_left (v.maps.leg b) _
  have z : n₀.raw.route.lowIndex (displace x₁ (κ.1+t)) = t := by
    simp [Layout.lowIndex,v.maps.route,v.maps.files.sizes,v.maps.files.origin_at h]
  have d : n₀.boss (displace x₁ (κ.1+t)) = B.rank g₁ := by
    rw [Notice.boss,z,Pack.Strip.key,v.maps.lower.flags,v.party]
    exact ((v.maps.files.ends g₁).2 _ (v.maps.leg b)).mpr (mem_packet.mp b)
  refine ⟨by rw [v.maps.total]; exact v.maps.files.bound h,?_,z,d,?_⟩
  · simp [Layout.high,v.maps.route,v.maps.files.sizes,v.maps.files.origin_at h]
  simp [Notice.root,z,d,v.headers,Agenda.Plan.last,v.maps.files.record.hi]

end

end

end

end NR53.Wedge.Spin.Deferred.Ledger.Masks.Palette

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
variable (v : InputRules n₀ x₁ r p e B j₁ γ base κ ω Δ x₀ D ρ π₁ H k σ ξ)

section

include v

theorem InputRules.strict (l : base g₁ ≤ t) (u : t < base g₁ + (γ g₁).nodes) :
    let o := displace x₁ (κ.1+t)
    let f := ω.2.1.2 t
    o < n₀.raw.count ∧ n₀.choices o = false ∧ n₀.script.duration o = f.2.2.2.1 ∧
    ∀ Z : List (Fin m), Z.Nodup → Exactly Δ (Group m (n₀.raw.bit o)) Z →
      n₀.script.target o = f.2.2.1 - weight (ξ ∘ e) Z ∧
      agreement n₀ r p o = colorAt p f.1 - weight (B.side ∘ e) Z := by
  obtain ⟨a,b,c,_,d⟩ := v.base_at (mem_packet.mpr ⟨l,u.le⟩)
  have z := d.trans (decide_eq_false u.ne)
  have w : ∀ i : Fin n, colorAt p i.val = B.side i := by
    intro i
    simp [v.maps.side,colorAt,palette,Branched.signs]
  dsimp only
  simp only [Notice.script,Script.target,Script.duration,agreement,Notice.times,Notice.choices,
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

theorem InputRules.regular (off : ∀ i ∉ x₀.hidden, i ∉ Δ) (a : ∀ i, i ∈ Z ↔ i ∈ Δ) :
    n₀.script.Regular (twist Z (blend e x₀ B.side (palette m r))) (agreement n₀ r p) := by
  apply v.maps.toMapSpec.regular rfl v.maps.high v.maps.length v.maps.sync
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

theorem Fusion.last_row (v : Fusion a n r p) (w : q < a.plan.1) :
    (∃ k < a.upper.table.1, a.route.origin (tip a.plan q) = tip a.upper.table k) ∨
    (∃ k < a.lower.table.1, a.route.origin (tip a.plan q) =
      a.upper.count + tip a.lower.table k) := by
  have b := Layers.ends v.high
  have d := Layers.ends v.low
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

theorem Fusion.last_high (v : Fusion a n r p) (w : q < a.plan.1)
    (z : a.route.high (tip a.plan q) = true) :
    ∃ k < a.upper.table.1, a.route.origin (tip a.plan q) = tip a.upper.table k := by
  rcases v.last_row w with h|⟨k,_,u⟩
  · exact h
  simp [Layout.high,v.route.count,u] at z

theorem Fusion.last_low (v : Fusion a n r p) (w : q < a.plan.1)
    (z : a.route.high (tip a.plan q) = false) :
    ∃ k < a.lower.table.1, a.route.lowIndex (tip a.plan q) = tip a.lower.table k := by
  rcases v.last_row w with ⟨k,b,u⟩|⟨k,b,u⟩
  · simp [Layout.high,v.route.count,u,v.high.ranges.blocks.room b] at z
  exact ⟨k,b,by simp [Layout.lowIndex,v.route.count,u]⟩

variable {u₂ u₃ : Stubs F}
theorem Draft.asRead (v : Draft n₀.raw x₁ r p e B j₁ γ base κ ω Δ x₀ D ρ π₁)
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

end
end NR53.Wedge.Spin.Deferred.Ledger.Masks.Palette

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
variable (v : InputRules n₀ x₁ r p e B j₁ γ base κ ω Δ x₀ D ρ π₁ H k σ ξ)

include v

theorem InputRules.tick (pin : ∀ g, (D g).pin = e (δ₀ g).pin) (g : V) :
    let t := base g + (γ g).nodes
    let b := (δ₀ g).pin
    let o := displace x₁ (κ.1+t)
    o < n₀.raw.count ∧ n₀.choices o = true ∧
    n₀.script.target o = edge (j₁ g) b (B.price g ∘ e) b ∧
    agreement n₀ r p o = edge (j₁ g) b (B.side ∘ e) b ∧
    n₀.script.duration o = (n₀.lengths (j₁ g).val : ℤ) := by
  obtain ⟨a,b,c,h,d⟩ := v.base_at (g₁:=g) (t:=base g + (γ g).nodes)
    (mem_packet.mpr ⟨Nat.le_add_right _ _,le_rfl⟩)
  have w : n₀.desk.log.route.2.2 (B.rank g) = (j₁ g).val := by
    rw [Base.rank,v.maps.axis,v.close.stored.link.pos]
  have q := d.trans (decide_eq_true rfl)
  have u := v.close.addr (B.mem g)
  change n₀.desk.now (B.rank g) = _ at u
  have l := v.close.price (B.mem g) (v.close.mem g)
  change n₀.desk.fee (B.rank g) _ = _ at l
  dsimp only
  simp only [Notice.script,Script.target,Script.duration,agreement,Notice.times,Notice.choices,
    tab_in _ _ a,Notice.test,Notice.make,b,Bool.false_or,q,h,w,Bool.false_eq_true,ite_false,
    ite_true,u,l,← v.close.tone (v.close.mem g),a,true_and]
  simp [edge,fees,hues,switch,pins,pin g,v.maps.axis]

end

structure Detailed (n₀ : Notice F) (x₁ : Agenda.Files) (r p : Mem Bool) (e : Fin m ↪ Fin n)
    (B : Base V n) (j₁ : V → Fin m) (γ : V → Spin.Structure (Fin n))
    (base : V → ℕ) (κ ω : Replace.Packet F) (Δ : Set (Fin m))
    (x₀ : Upper (Fin m)) (D : V → Act F n) (ρ : Fin m → Fin m)
    (π₁ : Fin m → ℤ) (H : Form F (Fin m → F)) (k : ℕ) (σ : Fin m → Bool)
    (ξ : Fin n → ℤ) (U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F))
    (l : List V) (Z : List (Fin m)) (H₀ : Form F (Fin m → F))
    (c₀ c₁ : Call F) (x y : Grid F) : Prop
    extends InputRules n₀ x₁ r p e B j₁ γ base κ ω Δ x₀ D ρ π₁ H k σ ξ where
  steps : Inquiries n₀ e B U D l κ ω c₀ c₁ x y
  high : Port c₀ e B l Z (contactForm B.sockets B U D l (Pad e H))
  low : LocalPort c₁ Δ H₀
  prepared : Pack.Checked m κ
  earlier : Pack.Checked n ω
  all : CutList l
  active : ∀ i, i ∈ Z ↔ i ∈ Δ

end NR53.Wedge.Spin.Deferred.Ledger.Masks.Palette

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

variable (v : Detailed n₀ x₁ r p e B j₁ γ base κ ω Δ x₀ D ρ π₁ H k σ ξ U₁
    l₁ Z₀ H₀ c₀ c₁ x y)
  (z₃ : Shelved e B D P τ₀ ξ γ U₁ j₁ δ₀ Γ U₀)
include v

theorem Detailed.matched :
    Script.Match n₀.script m (simulate n₀.script.1 n₀.choices c₀ c₁ x y)
      (invoke n₀.script.1 n₀.choices c₀ c₁) :=
  paired (v.maps.prepare v.prepared v.earlier v.high.exactMap x)
    (v.maps.prepare v.prepared v.earlier v.low.exactMap y) _

theorem Detailed.strict (u : base g₁ ≤ o) (f : o < base g₁ + (γ g₁).nodes) :
    LowerRequest e (orderTag n ω) ξ B.side H₀ (sessionAt n₀ m c₀ c₁ x y)
      (agreement n₀ r p) Δ o (displace x₁ (κ.1+o)) := by
  have b := mem_packet.mpr ⟨u,f.le⟩
  obtain ⟨h,q,l,w⟩ := v.toInputRules.strict u f
  obtain ⟨_,j₀,t₀,_,_⟩ := v.base_at b
  have z (i : Fin m) : n₀.raw.bit (displace x₁ (κ.1+o)) i.val = true ↔
      (orderTag n ω).zone o (e i) := by
    rw [v.maps.base_at b,Pack.Strip.mask,v.maps.lower.flags]
    rfl
  refine v.low.ask (v.maps.prepare v.prepared v.earlier v.low.exactMap y)
    h q ?_ l ?_ ?_
  · intro i
    change masks (sheet n₀.raw n₀.raw.plan) _ i.val = true ↔ (orderTag _ ω).zone o (e i)
    rw [v.maps.inside.read h (i.isLt.trans_eq v.maps.width)]
    exact z i
  · intro f g
    apply v.steps.small _ h j₀
    intro i
    simp only [logical,descend,t₀,v.maps.link,archiveRow]
    exact g i
  intro Z n z₀
  have d : Exactly Δ (Group m (n₀.raw.bit (displace x₁ (κ.1+o)))) Z :=
    fun i => (z₀ i).trans (and_congr (z i).symm Iff.rfl)
  obtain ⟨a,e⟩ := w Z n d
  refine ⟨a,?_⟩
  intro j t
  change (ω.2.1.2 o).1 = j.val at t
  rw [e,t,v.maps.side]
  simp [colorAt,palette,Branched.signs]

end NR53.Wedge.Spin.Deferred.Ledger.Masks.Palette
