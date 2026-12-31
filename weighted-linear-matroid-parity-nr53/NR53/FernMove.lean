import NR53.BriarOutput
import NR53.BundleListPaid

/-! A directory lists each fiber of a representative map exactly once. -/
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
variable {D₀ D₁ : Reserve.Index} {d : Reserve.Shelf} {A : Finset (Fin n)}
  {f : Fin n → Fin n} {b₃ : Mem ℕ} {tables : Reserve.Strand.Routes}

def Folders (f : Fin n → Fin n) (q : Reserve.Index) :=
  ∀ k, Reserve.Exact (q k) ∧ ∀ j, hit (q k) j ↔ ∃ i : Fin n, i.val = j ∧ (f i).val = k

theorem Folders.separate (u : Folders f D₀) (h : ListsAxes d A)
    (e : ∀ i ∈ A, f i = i) : Separated D₀ d.1 := by
  refine ⟨h.1.1,fun i _ => (u i).1.1,?_,?_⟩
  · intro j r
    obtain ⟨i,a,rfl⟩ := (h.hit_iff j).mp r
    obtain ⟨k,q,_⟩ := ((u i.val).2 _).mpr ⟨i,rfl,congrArg Fin.val (e i a)⟩
    exact Nat.zero_lt_of_lt q
  intro j k _ _ i p q
  obtain ⟨l,rfl,rfl⟩ := ((u j).2 _).mp p
  obtain ⟨r,h,rfl⟩ := ((u k).2 _).mp q
  rw [Fin.ext h]

theorem Folders.fibers (u : Folders f D₀) (h : ListsAxes d A) :
    ListsAxes (expand D₀ d.1) (univ.filter fun i => f i ∈ A) := by
  refine ⟨expand_exact ..,?_⟩
  ext k
  rw [← Cue.occurs_iff,axes,mem_image]
  change hit (expand _ _) k ↔ _
  rw [expand_hit]
  constructor
  · rintro ⟨j,r,g⟩
    obtain ⟨i,rfl,rfl⟩ := ((u j).2 _).mp g
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,(h.has _).mp r⟩,rfl⟩
  rintro ⟨i,p,rfl⟩
  exact ⟨(f i).val,(h.has _).mpr (mem_filter.mp p).2,((u _).2 _).mpr ⟨i,rfl,rfl⟩⟩

/-! Visiting only the routed fibers gives exactly all changed labels at cost linear in that number. -/
section

include y
theorem RoutesFor.relabels (z : RoutesFor w y b₃ tables) (a : Folders w.childHub D₀) :
    ListsAxes (expand D₀ tables.2.1) y.relabeled := by
  have e : (univ.filter fun i => w.childHub i ∈ movingHubs w y) = y.relabeled := by
    ext i
    simp only [mem_filter,mem_univ,true_and]
    exact (movingHubs_iff y i).symm
  rw [← e];exact a.fibers z.list

theorem RoutesFor.price (z : RoutesFor w y b₃ tables) (a : Folders w.childHub D₀) :
    listCost D₀ tables.2.1 ≤ 2*y.relabeled.card := by
  have e := a.separate z.list (fun _ h => (mem_filter.mp h).2.1)
  rw [listCost_eq e,(z.relabels y a).length,z.list.length,two_mul]
  apply Nat.add_le_add_left
  apply card_le_card
  intro i p
  rw [movingHubs_iff y,(mem_filter.mp p).2.1]
  exact p

end

end NR53.Front.Look.ScanEnv
