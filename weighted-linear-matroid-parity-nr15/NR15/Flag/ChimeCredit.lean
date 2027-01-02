import NR15.Flag.Chime
import NR15.Flag.ChimeTone
import NR15.Root.MdFolioSlots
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

def post (P : Parent F V n o rel) (start : V → ℕ) (j₀ : V) :=
  start j₀ + (P.pieces j₀).nodes

def barrier (P : Parent F V n o rel) (start : V → ℕ) (k : ℕ) :=
  ∃ j, post P start j = k

def buried (P : Parent F V n o rel) (start : V → ℕ) (u : Part F n)
    (N H : ℕ) (r₀ : Option ℕ) (i : Fin n) (k : ℕ) :=
  if barrier P start k then 0 else dueAt u.chart u.bits (tax N H r₀ u.bits) i k

def credit (P : Parent F V n o rel) (start : V → ℕ) (u : Part F n)
    (N H : ℕ) (r₀ : Option ℕ) (i : Fin n) :=
  ∑ k ∈ range u.chart.1, buried P start u N H r₀ i k

def applied (u : Part F n) (rates : ℕ → ℕ) (N H : ℕ) (r₀ : Option ℕ)
    (i : Fin n) (k : ℕ) :=
  if i ∈ Old.area n u.chart k ∧
      tax N H r₀ u.bits (Old.area n u.chart k) (u.bits (Old.pin n u.chart k))
    then rates k else 0

def isolated (P : Parent F V n o rel) (start : V → ℕ) (u : Part F n)
    (rates : ℕ → ℕ) (N H : ℕ) (r₀ : Option ℕ) (i : Fin n) (k : ℕ) :=
  if barrier P start k then applied u rates N H r₀ i k else 0

structure Timed (P : Parent F V n o rel) (start : V → ℕ) (u g : Part F n)
    (entries : V → Act F n) (rates : ℕ → ℕ) : Prop where
  parts : Sectors P.base P.pieces start u.chart
  synced : Synced (Function.Embedding.refl _) P.base entries g.shape g.owner g.fees (signs g.bits)
  hue : signs u.bits = P.base.side
  tidy : g.shape.Separate
  fixed : ∀ k < u.chart.1, ¬barrier P start k → rates k = spanTime u.chart k
  track : ∀ j, ∃ l α, g.shape.Site l α ∧
    Ledger.Position (Function.Embedding.refl _) P.base entries j l α g.owner g.fees (signs g.bits) ∧
    rates (post P start j) = l.toNat

namespace Timed
variable (a₀ : Timed P start u g entries rates)
include a₀

theorem area (j : V) :
    Old.area n u.chart (post P start j) = P.base.area j :=
  Set.ext fun i => a₀.parts.zone j i

theorem label (j : V) :
    Old.pin n u.chart (post P start j) = P.base.axis j := by
  simp [Old.pin,post,a₀.parts.label,(P.base.axis j).isLt]

theorem isolate_zero (v₀ : ∀ j : V, i ∈ P.base.area j → k ≠ post P start j) :
    isolated P start u rates N H r₀ i k = 0 := by
  unfold isolated
  split
  · next h₀ =>
      obtain ⟨j,rfl⟩ := h₀
      have y : i ∉ P.base.area j := fun h => v₀ j h rfl
      simp [applied,a₀.area,y]
  rfl

theorem boundary_eq (j : V) (h₀ : i ∈ P.base.area j) :
    isolated P start u rates N H r₀ i (post P start j) =
    added g.bits (tax N H r₀ g.bits) g.shape g.owner i := by
  obtain ⟨l,α,q,t,e⟩ := a₀.track j
  have h₁ := (t.zone i).mp h₀
  have m : g.owner i = (entries j).pin := t.pin _ h₁
  have r (k) (e : k ∈ P.base.area j) :
      signs g.bits k = Deferred.edge (P.base.axis j) (entries j).pin P.base.side k :=
    t.hue k ((t.zone k).mp e)
  have s : α.zone = P.base.area j := Set.ext fun k => (t.zone k).symm
  have h₂ : barrier P start (post P start j) := ⟨_,rfl⟩
  rw [isolated,ite_eq_left h₂,applied,a₀.area,a₀.label,added_at a₀.tidy q h₁,e,s,m]
  simp only [h₀,true_and]
  cases r₀ with
  | none => rfl
  | some b₀ =>
    have sz := edge_size (N:=N) (H:=H) a₀.hue (P.base.mem j) (a₀.synced.valid j).held.current r
    simp only [tax]
    refine if_congr ?_ rfl rfl
    unfold charged
    rw [score_at,score_at,sz]

theorem only :
    (∑ k ∈ range u.chart.1, isolated P start u rates N H r₀ i k) =
      added g.bits (tax N H r₀ g.bits) g.shape g.owner i := by
  by_cases xi : i ∈ g.shape.hidden
  · obtain ⟨j,h₀⟩ := a₀.synced.all i xi
    rw [sum_eq_single_of_mem (post P start j) (mem_range.mpr (a₀.parts.last j))]
    · exact a₀.boundary_eq _ h₀
    intro k _ h
    apply a₀.isolate_zero
    intro i₁ m
    have e : i₁ = j := by
      by_contra ne
      exact Set.disjoint_left.mp (P.base.apart _ _ ne) m h₀
    exact e.symm ▸ h
  rw [added_clear xi]
  exact sum_eq_zero fun k _ => a₀.isolate_zero fun j m =>
    False.elim (xi ((a₀.synced.hidden i).mpr ⟨j,m⟩))

theorem split :
    (∑ k ∈ range u.chart.1, applied u rates N H r₀ i k) =
      added g.bits (tax N H r₀ g.bits) g.shape g.owner i + credit P start u N H r₀ i := by
  rw [← a₀.only,credit,← sum_add_distrib]
  refine sum_congr rfl ?_
  intro k h
  by_cases e : barrier P start k
  · rw [isolated,buried,ite_eq_left e,ite_eq_left e,add_zero]
  rw [isolated,buried,ite_eq_right e,ite_eq_right e,zero_add,applied,a₀.fixed _ (mem_range.mp h) e]
  rfl

end Timed

end NR53.Wedge.Spin.Deferred.Nested.Cut.Chime
