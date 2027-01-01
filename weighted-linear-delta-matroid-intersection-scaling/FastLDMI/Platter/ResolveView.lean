import FastLDMI.Platter.Query

open Matrix Finset LDMI LDMI.Check Sum
open scoped Matrix symmDiff
namespace FastLDMI.Platter
open Global Global.Finder Polar Bundle Arms Arbor Scaling Small Pulse Redo
noncomputable section
set_option synthInstance.maxSize 1800
variable {T I K : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [Field K] [DecidableEq K] {F : Chart T I K} {X : Store (Axes T I) K}
    {L A : Square T I K} {x : Bed (Axes T I) K} {H D : Finset (Axes T I)}
    {Y Y₀ : Badge.Info (Axes T I) K} {z : Axes T I → Spoke.Cell (Axes T I) K}
    {N M R γ b c t n f g w a₀ m : ℕ} {ε C : ℝ}
    {d : Plan ε (Axes T I) K} {q : Cap} {h : Compressed.Catalog}
    {s : Surface (plant F) All x L}
    {tt : Axis T} {ii : Axis I} {ll : Axis (Axes T I)}

open Blocking.Tree

structure Chosen (F : Chart T I K) (g lim : ℕ) (j : Finset T) (r : Finset I) (l : ℕ) : Prop where
  feasible : F.tight j r
  maximal : F.saturated j r
  size : j.card = 2*l
  cap : l ≤ g
  exhausted : l < g → F.exhaustedAt j r lim
  stop : l = 0 → F.stopped

theorem Chosen.empty {j : Finset T} {r : Finset I}
    (a : Chosen F g b j r 0) (strict : ∀ e, F.tight ∅ e → e = ∅) :
    r = ∅ := by
  have p := a.feasible
  have z : j = ∅ := card_eq_zero.mp a.size
  rw [z] at p
  exact strict _ p

def permits (d : Plan ε (Axes T I) K) (n g : ℕ) (m : Axes T I → Axes T I) :=
  ∀ {F : Chart T I K} {x : Bed (Axes T I) K} {L : Square T I K}
    {Y : Badge.Info (Axes T I) K}, x.m = m →
    ∀ a : Showing (plant F) x L Y, ∀ v : Surface (plant F) All x L,
    Tall m Y (d.high g m) → Compressed.Range (a.shelf v).slots n g (d.high g m).card

theorem resolve (u : Compressed.Uniform h C ε) (tt : Axis T) (ii : Axis I)
    (z : Surface (plant F) All X.toBed L) (p : Alt F.mat)
    (r : Matched F X.q) (strict : ∀ e, F.tight ∅ e → e = ∅)
    {a : View (Axes T I) K} (l : Formed d (plant F) X L Y₀ γ g a)
    (ok : Fits T I n m g w) (limit : ℕ) (use : permits d n g X.m) :
    ∃ j R b, (query tt ii d.axis u n a F.live g).Ensures (· = (j,R,b))
        (total tt ii d.axis γ (fee C ε n) n m w R.card) ∧ Chosen F g limit j R b := by
  obtain ⟨y,⟨Y,v⟩,rfl⟩ := l
  let s := v.visible.shelf z
  have a : Root s univ := ⟨p,r,strict,v.visible.exact z⟩
  have off (i j) (k : s.slots.hub i = s.slots.hub j) : dense s i j = 0 := by
    unfold dense s
    rw [v.visible.rows z]
    exact v.visible.off z k
  have sh := shape v.visible z v.ordered (show d.high g X.m ⊆ sons univ X.m from filter_subset ..)
  obtain ⟨j,D,b,m,j₀⟩ := uniform u tt d.axis a ok sh (use rfl v.visible z v.ordered) off
  have e := extract_ok d.axis v.visible z v.marks (allowed a j₀)
  have x := assemble u tt ii d.axis a (v.visible.affordable z (v.short z)) j₀ m e
  obtain ⟨t,q,j₁,j₂,j₃⟩ := a.complete (n:=limit) j₀
  refine ⟨j,resolved s D,b,?_,t,q,j₁,j₂,j₃,?_⟩
  · have sq : dense s = board X.toBed Y := by
      unfold dense s
      rw [v.visible.rows z];rfl
    rw [v.height,v.table,← sq,← v.visible.slots z]
    exact x
  intro p
  subst b
  exact (a.stop ok.positive j₀).2

end
end FastLDMI.Platter
