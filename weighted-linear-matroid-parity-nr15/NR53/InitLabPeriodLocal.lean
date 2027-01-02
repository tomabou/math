import NR53.InitLabPeriodBook
import NR53.InitLabPeriodGrove

/-! A recorded nonbinary branch supplies its own small-tree computation in every book that keeps the occupied addresses. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Finset Front Phys Phys.Bands Phys.Bands.Level
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
    {n N D d e u r m N t : ℕ} {x : Cabinet F} {h : Pile F} {i j k a b : Fin n}
open Matrix Skew Skew.Hubs Wedge Wedge.Recover Packing
open scoped Classical
variable {C : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n}
  {s : Fin n → ℤ} {l : IndexStack F} {H p : ℕ}
  {α : Fin n → Fin p → Prop} {f : Fin n → Prop}
  {A : Tagged F (Fin n) (Fin p)} {v : Inventory F (Fin p) n}
open Recovery
variable {M : Finset (Fin n)} {Y E : Finset (Sample (Fin n))}
  {L : Set (Fin n)} {π ρ : Fin n → ℤ}
  {y : Recovery.Labels.Name (Recovery.Book F)} {R : Region}

def localMass (R : Region) := Recovery.mass (Recovery.rows R.M R.S R.x)

structure LocalPages (y : Recovery.Labels.Name (Recovery.Book F)) (W : Set ℕ)
    (R : Region) (m N : ℕ) (A : Tagged F (Fin n) (Fin p)) (j : Fin n)
    (L : Set (Fin n)) (π s : Fin n → ℤ) : Prop where
  scale : R.N ≤ N
  mass : localMass R = m+1
  few : (Recovery.below R.S R.x).card ≤ 12*localMass R
  present : ∀ C, Set.EqOn y.2.2 C W → Pages (y.1,y.2.1,C) R A j L π s

theorem SlotWitness.closed (g : SlotWitness M s π j t L A l Y)
    (lim : n ≤ 4*(massOf M+p+1)) :
    ∃ R, LocalPages ((massOf M,p),(l.2.1 j.val t).head,l.2.2)
      (IndexStack.used l) R (L.toFinset ∩ M).card (12*(n+1)) A j L π s := by
  obtain ⟨q⟩ := Packing.model g.past.toTrace
  let c := Sample.key M g.latest
  have e : Sample.Inside M Y (IndexStack.node M j L) Y :=
    ⟨Subset.rfl,fun _ _ t _ => t⟩
  have last : q.high c = IndexStack.node M j L :=
    (g.past.bounded _ (q.last c).1).antisymm (q.finish _ g.latest)
  let R := q.node c (q.mode c)
  have supports : (IndexStack.node M j L).1 = L.toFinset := by
    ext i
    simp [IndexStack.node]
  refine ⟨R,(q.scale _).2,?_,q.toEnds.grove.local_bound q.main.picks (some (c,q.mode c)),?_⟩
  · have eq : (Recovery.rows R.M R.S R.x).card = (q.B c ∩ M).card :=
      Grove.on_layer (c,q.mode c)
    unfold localMass Recovery.mass
    rw [eq,Sample.Ends.B,last,supports]
  intro C h
  have y := g.bind q e
  have a := y.finish lim (fun _ => last)
  rw [y.branch g.latest,Option.map_some] at a
  rw [supports,Set.coe_toFinset] at a
  exact a C h

theorem LocalPages.adapt {W : Set ℕ}
    (g : LocalPages y W R m N A j L π s)
    (e : ∃ c, ∀ i ∈ L, i ≠ j → ρ i = π i + c) :
    LocalPages y W R m N A j L ρ s :=
  ⟨g.scale,g.mass,g.few,fun C h => (g.present C h).adapt e⟩

end NR53.Branched.Rescan.Period
