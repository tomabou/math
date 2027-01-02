import NR53.InitLabPeriodAddress
import NR53.HistoryClosed
import NR53.PageSaved

/-! A page remains callable at any price that changes uniformly on the nonpivot coordinates. The cut support itself is unchanged. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Finset Front Phys Phys.Bands Phys.Bands.Level
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
    {n D d e u r m N t : ℕ} {x : Cabinet F} {h : Pile F} {i j k a b : Fin n}
open Matrix Skew Skew.Hubs Wedge Wedge.Recover Packing
open scoped Classical
variable {C : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n}
  {s : Fin n → ℤ} {l : IndexStack F} {H p : ℕ}
  {α : Fin n → Fin p → Prop} {f : Fin n → Prop}
  {A : Tagged F (Fin n) (Fin p)} {v : Inventory F (Fin p) n}
open Recovery Substitute Substitute.Pool
variable {M : Finset (Fin n)} {Y E : Finset (Sample (Fin n))}
  {L : Set (Fin n)} {π ρ : Fin n → ℤ}
  {y : Recovery.Labels.Name (Recovery.Book F)} {R : Region}

def Pages (y : Recovery.Labels.Name (Recovery.Book F)) (R : Region)
    (A : Tagged F (Fin n) (Fin p)) (j : Fin n) (L : Set (Fin n)) (π s : Fin n → ℤ) :=
  ∀ (u : Mem F) w b, Wedge.Recover.Query π s j L w b (atN n u) →
    Recovery.Book.Serves (y,u) R (Recovery.Book.responseTo A j u)

theorem Pages.adapt (q : Pages y R A j L π s)
    (e : ∃ c, ∀ i ∈ L, i ≠ j → ρ i = π i + c) : Pages y R A j L ρ s := by
  intro u w b a
  obtain ⟨d,g⟩ := query_of_add a e
  exact q u d b g

structure SlotWitness (M : Finset (Fin n)) (s π : Fin n → ℤ) (j : Fin n)
    (t : ℕ) (L : Set (Fin n)) (A : Tagged F (Fin n) (Fin p)) (l : IndexStack F)
    (Y : Finset (Sample (Fin n))) : Prop where
  past : Sample.Past M (IndexStack.node M j L) Y
  latest : IndexStack.node M j L ∈ Y
  bind : ∀ {E : Finset (Sample (Fin n))} (q : Model M E),
    Sample.Inside M E (IndexStack.node M j L) Y →
      Entry q (IndexStack.node M j L) Y A j π s (l.2.1 j.val t) l.2.2 (IndexStack.used l)

theorem witness (r : IndexStack.memory l M s π j t L A)
    (b : IndexStack.wide j L) : ∃ Y, SlotWitness M s π j t L A l Y := by
  obtain ⟨Y,m,u,v⟩ := r
  exact ⟨Y,m,u.mpr b,v⟩

theorem SlotWitness.pages (g : SlotWitness M s π j t L A l Y)
    (q : Model M E) (b : Sample.Inside M E (IndexStack.node M j L) Y)
    (lim : n ≤ 4*(massOf M+p+1))
    (final : q.high (Sample.key M (b.sub g.latest)) = IndexStack.node M j L) :
    let c := Sample.key M (b.sub g.latest)
    Pages ((massOf M,p),(l.2.1 j.val t).head,l.2.2) (q.node c (q.mode c)) A j L π s := by
  have y := g.bind q b
  have a := y.finish lim (fun _ => final)
  rw [y.branch g.latest,Option.map_some] at a
  have z : (↑(IndexStack.node M j L).1 : Set (Fin n)) = L := by
    ext i
    simp [IndexStack.node]
  rw [z] at a
  exact a l.2.2 (Set.eqOn_refl _ _)

end NR53.Branched.Rescan.Period
