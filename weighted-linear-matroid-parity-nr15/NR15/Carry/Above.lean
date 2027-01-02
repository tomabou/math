import NR15.Root.MdPhaseFull
import NR15.Root.MdStrands
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested

open Matrix Finset Module Skew Branched
open Wedge.Recover Ledger Ledger.Masks Ledger.Masks.Palette Ledger.Columns
open scoped symmDiff
variable {V F : Type} [Field F] [DecidableEq F] [Fintype V] [DecidableEq V] {n : ℕ}
variable {r₀ : Bool} {g : V}
  {B : Base V n} {D D' : V → Act F n} {θ ρ φ : Fin n → Fin n} {π₀ π χ τ π₁ χ₂ p₂ s₂ : Fin n → ℤ}
  {lₗ : ℤ} {j₀ i₀ : Fin n} {H M N K : Form F (Fin n → F)}
  {Γ : V → Upper (Fin n)} {U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {P : V → Tagged F (Fin n) (Fin n)}
  {l₀ l₁ : List V} {S₀ S₁ : Finset V}
  {c d a₁ a₂ : Upper (Fin n)} {β : Spin.Structure (Fin n)}
  {Q Q' : FamilyOut F (Fin n)}
  {A₀ A₁ G₀ G₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {R T : Ext F (Fin n → F) →ₗ[F] F}
  {X Y W : List (Fin n)}
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
local notation "Test" => Ext F (Fin n → F) →ₗ[F] F

variable {O : V → FamilyOut F (Fin n)} {k : ℕ} {δ : ℤ} {η : Fin n → ℤ}
  {f : Fin n → Fin n → Prop} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r p h : ℕ} {J V₀ : Selection p} {S S' : Selection r} {a : Layout p S n} 
  {A : Mat F r p} {w₀ : Fin p → ℤ} {L : Prices r h}


open Replace.Adaptive
open scoped Classical
variable {Δ : Finset (Fin n)} {y : Ext F (Fin n → F)}


variable {n₀ : Notice F} {x₁ : Agenda.Files} {base : V → ℕ} {ω κ : Replace.Packet F}
  {f j : Mem Bool} {σ : Fin n → Bool} {c₀ c₁ : Call F} {x' y' : Grid F}
  {u : ℕ} {Z₀ : List (Fin n)} {H₀ : Form F (Fin n → F)}



open NR15.Root.Weave NR53.Phys NR53.Repair.Actual
variable {s₁ s₀ s' : Fin n → Bool} {g₁ : V} {o : ℕ}


variable [NeZero n] {ν : Replace.Packet F} {x : Grid F}
open Agenda Pack

open NR15.Laurel NR15.Root.Migrate
variable {src dst low : Refill.File F} {t l : ℕ}

namespace Colors
variable (w : Colors n₀ x₁ f j B D base Γ src.tape low.tape dst.tape Δ s' c ρ π π₀ H u σ)
include w

open NR15.Height NR15.Root.Phase NR15.Tier.Track NR15.Root.Slice Cut
local notation "α₀" => (orderTag n src.tape)
local notation "β₀" => (orderTag n low.tape)
local notation "γ₀" => (orderTag n dst.tape)
local notation "β₁" => (NR15.Root.Phase.shifted (β₀) π₀ Δ)
local notation "d₁" => (fun o => displace x₁ (src.count + o))
local notation "rt" => (base g+Spin.Structure.nodes (skeleton Γ g))

open Circuit
variable (zd : dst.tape = n₀.script.refreshed n (simulate n₀.script.1 n₀.choices c₀ c₁ x' y'))
  {t₂ : ℕ} {cut : ℕ → Option ℤ} {paid : ℕ → Prop}
variable    (u₀ : Touches (orderTag n dst.tape) cut (↑Δ))

variable (glob : NR53.Recovery.Mid.Fir.Fast.Global (orderTag n low.tape) π₀ Δ)
local notation "walls" => (gates src.tape B x₁ base Γ)

variable {Λ : Set (Fin n)} {T₀ : ℕ}
local notation "d₀" => displace x₁


include zd in
theorem upper_data (b : o < src.count) :
    beginAt (γ₀) (d₀ o) = beginAt (α₀) o ∧ lengthAt (γ₀) (d₀ o) = lengthAt (α₀) o := by
  obtain ⟨h,_,x,y,_⟩ := w.top b
  change (dst.tape.2.1.2 (d₀ o)).2.2.1 = _ ∧ (dst.tape.2.1.2 (d₀ o)).2.2.2.1 = _
  rw [zd]
  have g := Script.flags (s:=n₀.script) (n:=n) (x:=simulate n₀.script.1 n₀.choices c₀ c₁ x' y') h
  change (n₀.script.refreshed n _).2.1.2 _ = _ at g
  rw [g]
  exact ⟨x,y⟩

theorem upper_edge (v : o < src.count) (e : Edge (γ₀) (d₀ o) t) :
    ∃ l, Edge (α₀) o l ∧ d₀ l = t := by
  obtain ⟨i,p,s,b,m,f₀⟩ := e
  have p' : i ∈ arm n src o := by
    change i ∈ Old.area n src.tape o
    rw [w.top_area v]
    exact p
  change i ∈ arm n dst t at m
  rcases w.located b with ⟨l,q,rfl,z⟩|⟨g,l,q,rfl,z⟩
  · rw [z] at m
    refine ⟨l,⟨i,p',(w.higher v q).mp s,q,m,?_⟩,rfl⟩
    intro k a₀ d x
    apply f₀ _ ((w.higher ((show o < k from a₀).trans (d.trans q)) (d.trans q)).mpr a₀)
      ((w.higher (d.trans q) q).mpr d)
    change i ∈ Old.area n dst.tape (displace _ _)
    rw [←w.top_area (d.trans q)]
    exact x
  rw [z] at m
  exact ((show d₀ o < d₁ l from s).not_ge (w.cross_before q v (Set.not_disjoint_iff.mpr ⟨i,p',m⟩)).le).elim

theorem ranges (p : ℕ → ℤ) :
    ∑ i ∈ range dst.count, p i =
     (∑ i ∈ range src.count, p (d₀ i)) + ∑ i ∈ range low.count, p (d₁ i) := by
  have q : x₁.total = src.count + low.count := w.paint.size
  have b : (range (src.count+low.count)).image (displace x₁) = range dst.count := by
    ext i
    constructor
    · rintro h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      rw [mem_range] at hj ⊢
      by_cases a₀ : j < src.count
      · exact w.bound₀ a₀
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt a₀)
      exact w.bound₁ (by omega : k < low.count)
    intro h
    rcases w.located (mem_range.mp h) with ⟨l,v,rfl,_⟩|⟨g,l,v,rfl,_⟩
    · exact mem_image.mpr ⟨l,mem_range.mpr (by omega),rfl⟩
    have := w.maps.leg v
    exact mem_image.mpr ⟨src.count+l,mem_range.mpr (Nat.add_lt_add_left this _),rfl⟩
  have z : Set.InjOn (displace x₁) (↑(range (src.count+low.count))) :=
    fun i h j u => w.paint.single i (by rw [q]; exact mem_range.mp h) j
      (by rw [q]; exact mem_range.mp u)
  rw [←b,sum_image z,sum_range_add]

end Colors
end NR53.Wedge.Spin.Deferred.Nested
