import NR53.WideLabTicketData

/-! The two physical price arrays, elapsed times and leaf pointers refer to the same cabinet. -/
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

structure Amend (n₀ : Notice F) (x₁ : Agenda.Files) (r p : ℕ) (e : Fin m ↪ Fin n)
    (B : Base V n) (j₁ : V → Fin m) (γ : V → Spin.Structure (Fin n))
    (base : V → ℕ) (κ ω : Replace.Packet F) (Δ : Set (Fin m))
    (x₀ : Upper (Fin m)) (D : V → Act F n) (ρ : Fin m → Fin m)
    (π₁ : Fin m → ℤ) (H : Form F (Fin m → F)) (k : ℕ) (σ : Fin m → Bool)
    (ξ : Fin n → ℤ) : Prop where
  maps : System n₀.raw x₁ r p e B j₁ γ base κ ω Δ x₀ D ρ π₁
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

theorem Notice.removed_eq (d : Lists n₀.mask m n₀.active)
    (a : ∀ i : Fin m, n₀.mask i.val = true ↔ i ∈ Δ)
    (b : ∀ i : Fin m, n₀.raw.old i.val = (e i).val) (c : ∀ i : Fin n, τ i.val = ξ i)
    (q : Z.Nodup) (h : Exactly Δ (Group m (n₀.raw.bit o)) Z) :
    n₀.removed o τ = weight (ξ ∘ e) Z := by
  let v : Fin n₀.active.1 → Fin m := fun i => ⟨_,(d.valid i.val i.isLt).1⟩
  rw [sum_weight _ _ q]
  unfold Notice.removed
  let f := fun i : Fin n₀.active.1 => n₀.raw.bit o (v i).val = true
  have w : (univ.filter f).image v = Z.toFinset := by
    ext i
    rw [List.mem_toFinset,h]
    constructor
    · intro z
      obtain ⟨k,b,rfl⟩ := mem_image.mp z
      exact ⟨(mem_filter.mp b).2,(a _).mp (d.valid k.val k.isLt).2⟩
    rintro ⟨y,l⟩
    obtain ⟨k,q,r⟩ := d.all i.val i.isLt ((a i).mpr l)
    have h : v ⟨k,q⟩ = i := Fin.ext r
    exact mem_image.mpr ⟨⟨k,q⟩,mem_filter.mpr ⟨mem_univ _,by unfold f;rw [h];exact y⟩,h⟩
  rw [← w,sum_image (show Set.InjOn v ↑(univ.filter f) from fun i _ j _ h =>
    Fin.ext (d.inject _ i.isLt _ j.isLt (congrArg Fin.val h))),sum_filter]
  refine sum_congr rfl ?_
  intro i _
  change (if f i then τ (n₀.raw.old (v i).val) else 0) =
    if f i then ξ (e (v i)) else 0
  rw [b,c]

/-! Unchanged upper prices, times and signed row labels. -/
section
variable (v : Amend n₀ x₁ r p e B j₁ γ base κ ω Δ x₀ D ρ π₁ H k σ ξ)

section

include v

theorem Amend.top (b : o < κ.1) :
    let t := displace x₁ o
    let f := κ.2.1.2 o
    t < n₀.raw.count ∧ n₀.choices t = true ∧ n₀.script.target t = f.2.2.1 ∧
    n₀.script.duration t = f.2.2.2.1 ∧ n₀.grade r p t = Notice.signAt r f.1 := by
  have h : o < x₁.total := by rw [v.maps.files.total];omega
  have l : displace x₁ o < n₀.raw.count :=
    by rw [v.maps.total]; exact v.maps.files.bound h
  have d : n₀.raw.route.origin (displace x₁ o) = o := by
    rw [v.maps.route,v.maps.files.origin_at h]
  have z : n₀.raw.route.high (displace x₁ o) = true := by
    rw [Layout.high,d,v.maps.route,v.maps.files.sizes]
    exact decide_eq_true b
  dsimp only
  simp only [Notice.script,Script.target,Script.duration,Notice.grade,Notice.times,Notice.choices,
    tab_in _ _ l,Notice.test,Notice.make,z,d,Pack.Strip.key,v.maps.upper.flags,ite_true,
    Bool.true_or,true_and,l]

theorem Amend.start :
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

theorem Amend.base_at (b : t ∈ Agenda.packet γ base g₁) :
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

end NR53.Wedge.Spin.Deferred.Ledger.Masks
