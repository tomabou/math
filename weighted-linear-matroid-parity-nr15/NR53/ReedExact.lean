import NR53.ReedBounds
import NR53.ReedDiff

/-! The two filtered lists have exactly the entering and leaving sets, without duplicate entries. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look.ScanEnv
open Finset Reserve Alarm OrderTree Reserve.Splice Reserve.Bundle Reserve.Head
open Skew Skew.Hubs Wedge Skew.Hubs.Delayed Scope
open Stages Phys Phys.Bands Activity Pilot
variable {F X : Type} [Field F] [DecidableEq F] {n : ℕ} {U H : Type} [Fintype U]
  {D : Family F (Fin n) U} {R : Hubs D H} {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
  {w : Look R x P} {c : w.ScanEnv} {u v z : c.Place} {i : Fin n} {K C k t τ b e l j r m : ℕ}
variable {α κ α' : ℕ} {g : OrderTree.Log.Book}
open Reserve.Panel
variable {s : Pause F} {d₀ : Delayed.Desk F w.peel.Tops (Fin n)} {T : Finset ℕ}
  {q : Reserve.Index} {a : c.Place} {t₄ e₄ j₄ m₄ : ℕ}
variable {a₀ b₀ v₀ v₁ : Delayed.Desk F w.peel.Tops (Fin n)}
  {axis root d h₀ : Fin n} {names : Mem ℕ} {r₀ : Fin n → F} {N : ℕ}
variable (y : Look w.peel.hubs (hopBack x) w.peel.parts)
open Skew.Hubs.EndTime Wedge.Ladder Reserve.Recall Skew.Hubs.Guide Classical
variable {extras : Mem Recall.Label} {order : RankMap} {old : Mem ℕ}
open OrderTree.Log.Renew
variable {b₁ b₂ : ℕ} {g₁ : Mem ℕ} {i' : Fin n}
variable {src : Ids} {i₀ i₁ : Fin n}
open Skew.Hubs.Strand
variable {B₀ : ℕ} {b₂' : Fin n → Fin n}

variable {tips : Mem ℕ} {roots : Ids} {stops : ℕ}

open Reserve.Strand

def ListsAxes (r : Reserve.Shelf) (A : Finset (Fin n)) : Prop :=
  Reserve.Exact r ∧ Log.Renew.ids r.1 = axes A

def Flips (a b : Finset (Fin n)) (d : Reserve.Shelf × Reserve.Shelf) :=
  ListsAxes d.1 (b \ a) ∧ ListsAxes d.2 (a \ b)

theorem delta_complete {b : Log.Book} {A B : Finset (Fin n)} {ρ σ : Fin n → ℕ}
    {H J : ℕ} {T₀ T₁ : Finset ℕ} {v w : Fin n → Bool}
    (a : Log.Shows H T₀ g v A ρ) (e : Log.Shows J T₁ b w B σ)
    (z : ∀ k, Reserve.occurs src k → k < n)
    (u : ∀ i : Fin n, i ∈ A → i ∉ B → Reserve.occurs src i.val) :
    ListsAxes (Reserve.Strand.delta g b src) (A \ B) := by
  refine ⟨delta_exact ..,?_⟩
  ext k
  rw [← Cue.occurs_iff,axes,mem_image]
  change hit (Reserve.Strand.delta g b src) k ↔ _
  rw [delta_hit]
  constructor
  · rintro ⟨h,u,v⟩
    let i : Fin n := ⟨k,z k h⟩
    exact ⟨i,mem_sdiff.mpr ⟨(a.member_iff i).mp u,mt (e.member_iff i).mpr v⟩,rfl⟩
  rintro ⟨i,t,rfl⟩
  obtain ⟨p,q⟩ := mem_sdiff.mp t
  exact ⟨u i p q,(a.member_iff i).mpr p,mt (e.member_iff i).mp q⟩

include y in
theorem Scanned.flip_exact (p : Scanned u s d₀ T t e j m l)
    (r : logFactor n ≤ c.β) (a : Log.Listed roots w.openingRoots)
    (q : roots.1 ≤ w.openingRoots.card) {T₁ : Finset ℕ}
    (z : Log.Shows c.height T₁ g y.dye y.ranksIn (w.nextOrder y d₀)) :
    Flips w.ranksIn y.ranksIn (flipLists c.tree g (c.changesAt s roots).1) := by
  have v : ∀ k, Reserve.occurs (c.changesAt s roots).1 k → k < n :=
    fun k e => p.front_bound y r a q e
  have e (i : Fin n) (h : ¬Reserve.occurs (c.changesAt s roots).1 i.val) :
      i ∈ w.ranksIn ↔ i ∈ y.ranksIn := by
    simp only [ranksIn,mem_filter,mem_univ,true_and]
    exact p.frozen y r a h
  exact ⟨delta_complete z c.file v (fun i b g => by_contra fun d => g ((e i d).mpr b)),
    delta_complete c.file z v (fun i b g => by_contra fun d => g ((e i d).mp b))⟩

end NR53.Front.Look.ScanEnv
