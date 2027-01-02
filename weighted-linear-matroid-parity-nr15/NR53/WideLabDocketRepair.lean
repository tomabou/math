import NR53.WideLabDocketVacant
import NR53.WideLabReleaseReplay
import NR53.LapwingClockData

/-! Interleave the verified cut groups and recover the exact simultaneous restoration as one physical depot. -/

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

open Branched.Rescan.Period Branched.Rescan.Period.Bound Wedge.Recover
variable {C₁ : Form F (Fin m → F)} {root : Fin n → Fin n}
  {d₄ p₂ h₄ cap age : ℕ} {K : Mat F d₄ p₂} {w₀ : Fin p₂ → ℤ}
  {L : Prices d₄ h₄} {J M : Selection p₂} {S : Selection d₄}
  {τ₂ : Reprice.Task (Ordinary.Name p₂ S) m}
  {b₀ : Addr} {l₂ : Ordinary.Answer} {π₂ : Fin m → ℤ}
  {board : Flip.Board F} {χ₂ : Fin m → Bool}
  {tags : Finset (Fin p₁)} {sample : Ext F (Fin m → F)}
variable (v : Registered n₀ x₁ r p e B j₁ γ base κ ω Δ x₀ D ρ π₁
    (forestForm H A₀) k σ ξ U₁ l₁ Z₀ H₀ c₀ c₁ x y)
  (z₃ : Shelved e B D P τ₀ ξ γ U₁ j₁ δ₀ Γ U₀)
include v

set_option maxHeartbeats 1400000 in
theorem Registered.replay
    (upper : Upper.Kept (orderTag m κ).Known r₀ 0 x₀ ρ π₁ τ₁ (tones m r) Q A₀)
    (inner : FitsInside x₀.full A₀ (physical (forestForm H A₀)))
    (cards : Shelves B C root ξ τ₀ P γ U₁ (orderTag n ω) base)
    (lo : physical H₀ = C.submatrix e e) (tim : Timed x₀ n₀.lengths)
    (odd : ∀ i, tones m r i % 2 = 1) (colors : x₀.uniform (tones m r))
    (low : ∀ g, (γ g).uniform B.side) (legal : Legal τ₁ (tones m r) H)
    (sel : Every (remnant e B D P) Set.univ tags sample)
    (nz : vac ((forestForm H A₀).C sample) ≠ 0)
    (mark : footprint (τ₀ ∘ e) tags = Δ)
    (a : Filled Γ x₀ α univ)
    (b : Restored α x₀.hidden (blend e x₀ ξ π₁) (blend e x₀ B.side (tones m r)) τ₁
      (∑ g, amounts B D g) (∑ g, weights B D g) H
      ((chain z₃.base U₀ δ₀ l₁).trans A₀) Z₀ π₂ C₁)
    (order : α.Pairs (Restart.eitherWay τ₂)) (zone : α.zone = Restart.realm τ₂)
    (file : Restore.Stamp K w₀ L J S l₂ τ₂ b₀ (physical C₁)
      (twist Z₀ (blend e x₀ B.side (tones m r))) (twist Z₀ (blend e x₀ ξ π₁)) χ₂)
    (lit : Flip.Encodes board (physical C₁) χ₂)
    (sign : Branched.signs χ₂ = twist Z₀ (blend e x₀ B.side (tones m r)))
    (ext : ∀ i ∉ Restart.realm τ₂, π₂ i = twist Z₀ (blend e x₀ ξ π₁) i)
    (open₀ : ∀ i ∈ M, (Branched.layout τ₂).leg (i,false) ∉ x₀.hidden)
    (see : ∀ i ∈ x₀.zone, i ∉ x₀.hidden → Sight χ₂ cap i x₀.full age) :
    Restore.Granted K w₀ L J M S l₂
      (Restore.issue m d₄ p₂ b₀ l₂ board n₀.script (invoke n₀.script.1 n₀.choices c₀ c₁))
      cap age := by
  have sync := v.maps.sync
  obtain ⟨Y,β,mov,f,sz⟩ := z₃.column (time:=restoredTime n₀ j₁) sync upper
    v.maps.length v.maps.files.first (fun l b q g h => tim l b q _ h)
  have w : l₁.toFinset = univ := by
    ext g; simp [v.all.all g]
  have down := v.low_answers z₃ lo cards.stored (whole_blank z₃ sync upper inner)
  obtain ⟨uni,Z,q,R,res,mem,sv,mk⟩ := z₃.replay sync upper inner odd
    v.all.nodup w colors low legal sel nz mark (v.top_answers z₃) down mov f v.start
  have width : n₀.script.width = m := v.maps.width.symm
  have count : n₀.script.count = β.nodes := by
    rw [← sz,(remap_position z₃ _).1,← v.maps.length]
    change n₀.raw.count = _
    rw [v.maps.total,v.maps.files.total,← v.maps.files.mass,v.maps.files.record.place_eq]
  refine Restore.replay file a f.filled mov order zone uni b res
    (fun i => (v.active i).trans (mem i).symm) lit sign ext open₀ see count width ?_
    sv v.maps.inside.sorted.checked mk (v.regular ?_ v.active) v.matched
  · intro i
    change (n₀.script.session m x).charge 0 i = _
    rw [v.start (Λ:=Set.univ) i (Set.mem_univ _)]
    simp only [twist,v.active]
  exact fun i h w => h (b.hidden _ ((v.active i).mpr w))

end NR53.Wedge.Spin.Deferred.Ledger.Masks
