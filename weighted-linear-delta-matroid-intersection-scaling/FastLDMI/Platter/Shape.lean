import FastLDMI.Platter.Form
import FastLDMI.Global.Finder.Response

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

theorem Sound.short {y : State (Axes T I) K}
    (u : Sound (plant F) x L Y₀ γ H (sons univ x.m) y Y)
    (v : Surface (plant F) All x L) :
    Short x.m Y H :=
  fun i => u.reduced i (mem_sons.mpr ⟨mem_univ _,v.fixed _ trivial⟩)

theorem shape (u : Showing (plant F) x L Y) (v : Surface (plant F) All x L)
    (a : Tall x.m Y H) (p : H ⊆ sons univ x.m) :
    Compressed.Shape (u.shelf v).slots H := by
  refine ⟨(u.shelf v).valid_slots,u.full v,?_,?_,?_,?_⟩
  · intro i
    exact v.single trivial rfl
  · intro i j q
    exact v.isolated (i:=inl i) trivial rfl trivial
      (q.trans (v.single (i:=inl i) trivial rfl).symm)
  · intro i h
    exact (mem_sons.mp (p h)).2
  rw [u.slots v]
  exact a

theorem ordered (u : Showing (plant F) x L Y) (v : Surface (plant F) All x L)
    (a : Tall x.m Y H) (p : H = sons univ x.m) : (u.shelf v).slots.Ordered := by
  rw [u.slots v]
  intro i _ j _ y
  exact a i j (by rw [p]; exact mem_sons.mpr ⟨mem_univ _,v.fixed _ trivial⟩) y

variable {r : Shelf s.ports K} {t₀ : Finset T}

theorem allowed (a : Root r univ) (b : Query.Selected (wire r) F.live g t₀ D w) :
    r.slots.Allowed (r.ranking.toTrack.top D) := by
  obtain ⟨j,q,_⟩ := a.layered.read b.mem b.reg b.max
  have e : r.ranking.toTrack.top D = r.selected j := by
    ext i; exact (q i).trans Shelf.ends
  rw [e]
  exact Shelf.allowed j

theorem countable (a : Root r univ) (b : Query.Selected (wire r) F.live g t₀ D w)
    (u : r.Affordable H 1) :
    (Shelf.charged r.slots.track r.slots.hub H D).card ≤ 2*(resolved r D).card := by
  have k : Shelf.charged r.slots.track r.slots.hub H D =
      Shelf.charged r.ranking.toTrack r.slots.hub H D := by
    simp only [Shelf.charged,r.top]
  rw [k]
  exact Finder.count a b u le_rfl

end
end FastLDMI.Platter
