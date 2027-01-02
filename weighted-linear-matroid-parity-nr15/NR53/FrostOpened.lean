import NR53.FrostBucket
import NR53.FrostBound
import NR53.FrostPull

/-! The registered root lists are nonempty, internally unique and pairwise disjoint. -/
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
variable {index : Reserve.Strand.Register} {A₁ : Finset (Fin n)} {f₁ : Fin n → Fin n}
variable {a₃ : Filing} {f₂ : Mem ℕ}
variable {top baseKey : Mem ℕ} {lit : Reserve.Index} {raw : Mem (Pile F)}
  {a₄ : Filing} {k₄ : ℕ} {j₀ : Fin n}

theorem inspect_separated (a : Folders w.guide.stage.pin D₀)
    (u : w.Outline baseKey top lit) (r : Log.Listed roots w.openingRoots)
    (b : roots.1 ≤ w.openingRoots.card) :
    Separated (inspectAt D₀ top lit roots) roots := by
  refine ⟨simple_listed r b,?_,?_,?_⟩
  · intro k e
    rw [inspectAt_read e]
    obtain ⟨i,q,rfl⟩ := listed_root r b e
    exact (at_bucket q a u).1.1
  · intro k e
    rw [inspectAt_read e]
    obtain ⟨i,q,rfl⟩ := listed_root r b e
    obtain ⟨l,p,_⟩ := ((at_bucket q a u).2 _).mpr
      ⟨i,rfl,(root_open q).2.1,.inr (.inr rfl)⟩
    exact Nat.zero_lt_of_lt p
  intro j k e v l h f
  rw [inspectAt_read e] at h
  rw [inspectAt_read v] at f
  obtain ⟨i,r₁,rfl⟩ := listed_root r b e
  obtain ⟨j,r₂,rfl⟩ := listed_root r b v
  obtain ⟨d,rfl,g,_⟩ := ((at_bucket r₁ a u).2 _).mp h
  obtain ⟨y,h,y',_⟩ := ((at_bucket r₂ a u).2 _).mp f
  rw [Fin.ext h,g] at y'
  rw [y']

/-! The sparse directory lists exactly the addresses where the saved top record is needed. -/
theorem read_visits (a : Folders w.guide.stage.pin D₀)
    (u : w.Outline baseKey top lit) (r : Log.Listed roots w.openingRoots)
    (b : roots.1 ≤ w.openingRoots.card) :
    ListsAxes (inspectMembers D₀ top lit roots) (visited w top) := by
  refine ⟨Bundle.expand_exact ..,?_⟩
  ext k
  rw [← Cue.occurs_iff,axes,mem_image]
  change hit (Bundle.expand _ _) k ↔ _
  rw [Bundle.expand_hit]
  constructor
  · rintro ⟨j,e,g⟩
    rw [inspectAt_read e] at g
    obtain ⟨i,d,rfl⟩ := listed_root r b e
    obtain ⟨z,rfl,t,q⟩ := ((at_bucket d a u).2 _).mp g
    exact ⟨z,mem_filter.mpr ⟨mem_univ _,by rw [t];exact ⟨d,q⟩⟩,rfl⟩
  rintro ⟨i,h,rfl⟩
  obtain ⟨z,g⟩ := (mem_filter.mp h).2
  have e := (r _).mp z
  refine ⟨_,e,?_⟩
  rw [inspectAt_read e]
  exact ((at_bucket z a u).2 _).mpr ⟨i,rfl,rfl,g⟩

theorem visit_fee (a : Folders w.guide.stage.pin D₀)
    (u : w.Outline baseKey top lit) (r : Log.Listed roots w.openingRoots)
    (b : roots.1 ≤ w.openingRoots.card) :
    listCost (inspectAt D₀ top lit roots) roots = (visited w top).card + roots.1 := by
  rw [listCost_eq (inspect_separated a u r b),← (read_visits a u r b).length]
  rfl

/-! Before a new matrix is available, the old stack itself supplies every outgoing pointer. -/
def HeaderReads (w : Look R x P) (raw : Mem (Pile F)) :=
  ∀ i : Fin n, w.opening (w.parts.ofAxis i) → Reserve.Strand.pointers raw i.val = (w.childHub i).val

theorem Filed.pulled (a : Filed w.guide.stage.pin a₃)
    (o : w.Conforms baseKey) (u : w.Outline baseKey top lit)
    (h : HeaderReads w raw) (z : ListsAxes d (visited w top)) :
    Filed w.childHub (pullFiles a₃ (Reserve.Strand.pointers raw) d.1).1 ∧
    ListsAxes (pullFiles a₃ (Reserve.Strand.pointers raw) d.1).2 (splitting w) := by
  have eq (i) (b : i ∈ visited w top) :=
    h i ((opening_self w _).mp (mem_filter.mp b).2.1)
  refine ⟨a.change z eq (fun i t => by_contra fun g =>
    t (visit_cover o u (mem_filter.mpr ⟨mem_univ _,g⟩))),(gather_spec _ blank_exact _).1,?_⟩
  ext k
  rw [← Cue.occurs_iff,axes,mem_image]
  change hit (changeList _ _ _) k ↔ _
  rw [pull_hit]
  constructor
  · rintro ⟨e,v⟩
    obtain ⟨i,g,rfl⟩ := (z.hit_iff _).mp e
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,fun r => v ((a.key i).trans
      ((congrArg Fin.val r).trans (eq i g).symm))⟩,rfl⟩
  rintro ⟨i,g,rfl⟩
  have v := visit_cover o u g
  exact ⟨(z.has _).mpr v,fun r => (mem_filter.mp g).2
    (Fin.ext ((a.key i).symm.trans (r.trans (eq i v))))⟩

end NR53.Front.Look.ScanEnv
