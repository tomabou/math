import NR15.Root.MdRules
import NR15.Root.MdSinks
import NR15.Root.MdColumns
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
  {τ₄ : Mem ℤ} {χ : Fin m → ℤ} {g₀ : Mem ℤ}
  {μ : Pack.Strip} {u : Mem ℕ} {δ : ℝ}

variable {Δ : Set (Fin m)} {e : Fin m ↪ Fin n} {idx : Mem ℕ} {κ ω : Replace.Packet F}
  {ξ : Fin m → ℤ} {Z : List (Fin m)} {A : Set (Fin n)} {x₀ : Upper (Fin m)}
  {V : Type} [Fintype V] [DecidableEq V] {j₁ : V → Fin m} {B : Base V m}

variable {κ₁ : Archive F (Fin m)} {κ₀ : Archive F (Fin n)}
  {α : Spin.Structure (Fin m)} {z₂ : ℤ} {ρ : Fin m → Fin m}
  {D : V → Act F m} {π₁ : Fin m → ℤ}
open Columns

variable {M₀ : V → Upper (Fin m)} {base : V → ℕ}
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
  {U₁ : V → Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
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


open NR53.Wedge.Spin.Deferred.Nested
variable {θ : Fin m → Fin m} {O : V → FamilyOut F (Fin m)}
  {Q : FamilyOut F (Fin m)} {τ : Fin m → ℤ}
local notation "e₀" => (Function.Embedding.refl (Fin m))
variable (v : Detailed n₀ x₁ r p (Function.Embedding.refl _) B B.axis (skeleton M₀) base
    κ ω Δ x₀ D ρ π₁ H k σ ξ U₁ l₁ Z₀ H₀ c₀ c₁ x y)
  (z₃ : Deferred.Nested.Saved B θ ξ M₀ U₁ O) (hist : Lineage B D)
include v

theorem Detailed.top_answers :
    Sources (z₃.storage hist) (orderTag m κ) π₁ (palette m r) H (post (skeleton M₀) (x₁.door ∘ B.rank))
      (sessionAt n₀ m c₀ c₁ x y) (agreement n₀ r p) Δ := by
  apply sources (slots₀:=B.sockets) (z₃.storage hist) z₃.operator v.close.valid v.all
  intro o b j t f d
  change o < κ.1 at b
  change (κ.2.1.2 o).1 = j.val at t
  rw [← v.maps.files.above b]
  obtain ⟨h,q,w,l,g⟩ := v.toInputRules.top b
  refine v.high.ask (v.maps.prepare v.prepared v.earlier v.high.exactMap x)
    v.maps.axis v.all v.active h q ?_ (v.steps.large _ h _ ?_) w ?_ l
  · intro i
    change masks (sheet n₀.raw n₀.raw.plan) _ i.val = true ↔ (orderTag m κ).zone o i
    rw [v.maps.inside.read h (i.isLt.trans_eq v.maps.width),v.maps.top b,
      Pack.Strip.mask,v.maps.upper.flags]
    rfl
  · intro i
    have c : o < x₁.total := by rw [v.maps.files.total];omega
    simp only [logical,rise,v.maps.route,Layout.high,v.maps.files.origin_at c,
      v.maps.files.sizes,decide_eq_true b,ite_true,archiveRow]
    exact d i
  rw [g,t]
  simp [colorAt,palette,Branched.signs]


include z₃ in
theorem Detailed.cut_answers (g : V) :
    Deferred.Nested.Tick B D M₀ U₁ B.sockets l₁ H (sessionAt n₀ m c₀ c₁ x y) (agreement n₀ r p) Δ
      (inset (skeleton M₀) (x₁.door ∘ B.rank) B.rank) (restoredTime n₀ B.axis) g := by
  let t := base g + (skeleton M₀ g).nodes
  have b : t ∈ Agenda.packet (skeleton M₀) base g := mem_packet.mpr ⟨Nat.le_add_right _ _,le_rfl⟩
  have z : displace x₁ (κ.1+t) =
      inset (skeleton M₀) (x₁.door ∘ B.rank) B.rank g + (M₀ g).nodes := by
    rw [v.maps.files.below b]
    simp [t,port,skeleton]
  unfold Deferred.Nested.Tick
  dsimp only
  rw [← z]
  obtain ⟨h,q,w,l,g₀⟩ := v.toInputRules.tick (δ₀:=D) (fun _ => rfl) g
  refine v.high.ask (v.maps.prepare v.prepared v.earlier v.high.exactMap x)
    v.maps.axis v.all v.active h q ?_ (v.steps.large _ h _ ?_) w l g₀
  · intro i
    change masks (sheet n₀.raw n₀.raw.plan) (displace x₁ (κ.1+t)) i.val = true ↔ i ∈ (M₀ g).zone
    rw [v.maps.inside.read h (i.isLt.trans_eq v.maps.width),v.maps.base_at b,z₃.zone,
      Pack.Strip.mask,v.maps.lower.flags]
    exact v.maps.tail g i
  intro i
  obtain ⟨_,f,_,b₀,_⟩ := v.base_at b
  change rise n₀ _ (displace x₁ (κ.1+t)) i.val = _
  rw [rise,f,ite_eq_right (by decide),v.maps.link,b₀,Base.rank,v.close.addr (B.mem g),
    pins,charge_one]
  by_cases h : i = (D g).pin
  · simp [h]
  have q : (e₀ i).val ≠ (D g).pin.val := fun y => h (Fin.ext y)
  rw [ite_eq_right q,ite_eq_right h]


theorem Detailed.low_answers
    (entry : Logged B θ ξ M₀ U₁ O (orderTag m ω) base H₀)
    (w : Upper.Kept (orderTag m κ).Known true 0 x₀ ρ π₁ τ (palette m r) Q A₀)
    (f : FitsInside x₀.full A₀ (Spin.physical H)) :
    Sinks (z₃.storage hist) (inset (skeleton M₀) (x₁.door ∘ B.rank) B.rank) (restoredTime n₀ B.axis)
      (sessionAt n₀ m c₀ c₁ x y) (agreement n₀ r p) Δ := by
  refine sinks z₃ hist v.close.valid v.all (v.cut_answers z₃) ?_ entry ?_
  · intro h
    obtain ⟨l,a,q,j⟩ := v.maps.sync.hit h
    have z₀ : (M₀ h).zone = a.zone := by
      rw [z₃.zone]
      exact Set.ext j.zone
    rw [z₀]
    exact clear_site w f q
  intro g i h
  have b : base g + i ∈ Agenda.packet (skeleton M₀) base g :=
    mem_packet.mpr ⟨Nat.le_add_right _ _,Nat.add_le_add_left (by simpa [skeleton] using h.le) _⟩
  have z := v.strict (Nat.le_add_right (base g) i) (Nat.add_lt_add_left (by simpa [skeleton] using h) _)
  rw [v.maps.files.below b,port,Nat.add_sub_cancel_left] at z
  exact z

end NR53.Wedge.Spin.Deferred.Ledger.Masks.Palette
