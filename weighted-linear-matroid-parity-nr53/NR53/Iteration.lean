import NR53.Depth

/-! P.1.2. Correctness and decrease for every choice satisfying the
local selection test and the two checked matrix conditions. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Compact
open Matrix Finset CrossInverse Neat Locations
variable {F : Type} [Field F] {r p h k e : ℕ}
  {L : Mat F r p} {w : Fin p → ℤ} {J : Selection p}
  {A : Mat F (r+h+h) (p+h)} {D : Prices (r+h+h) e}
  {B : Matrix (Fin (r+h+h)) (Fin (r+h+h)) F}
  {f : Fin (r+k) → Fin (r+h)} {g : Fin k → Fin h} {ρ : Fin e → Fin e}
  {v : ℕ} {G : Locations (r+h+h) e v} {u : Fin v → ℕ}
  (s : Compact L w J A D)

abbrev charges (h : ℕ) (w : Fin p → ℤ) := Extra.pay h (fun i => 2*w i)

theorem even (w : Fin p → ℤ) (i) (_ : i ∈ tailSet p h) : Even (charges h w i) := by
  unfold charges Extra.pay
  split <;> simp

include s

theorem rebuild (pos : 0 < r) :
    ∃ G : Locations (r+h+h) e (D.live.card+1), G.Fits D ∧ G.Paths D ∧
      (G.nodes univ).Reduced (r+h+h) := by
  have n := s.basis.2
  have t : (univ : Selection (r+h+h)).card = r+h+h := by simp
  obtain ⟨G,a,b,c⟩ := Hierarchy.rebuild s.nest s.weak.odd s.simple (by omega) (by omega)
  exact ⟨G,a,b,by rwa [t] at c⟩

theorem height (pos : 0 < r) : D.live.card+1 ≤ 2*(r+h+h) := by
  obtain ⟨_,_,_,t⟩ := s.rebuild pos
  exact t.vertices.2

theorem many (wide : 5*r < 2*h) (fit : G.Fits D)
    (red : (G.nodes univ).Reduced (r+h+h)) (eq : D.live.card+1 = v) :
    D.live.card+1 ≤ 64*(Cleared.pick G (tailSet (r+h) h)).card := by
  have sub : tailSet p h ⊆ Extra.encode J univ := by
    intro i hi
    obtain ⟨j,rfl⟩ := tail_iff.mp hi
    exact (Extra.mem_last _ _ _).mpr (mem_univ _)
  have a := s.cleared.stop_or_many (n := r) fit red eq (by simp) sub (by simp)
  rw [tail_card] at a
  omega

theorem widths (wide : 5*r < 2*h) (fit : G.Fits D)
    (red : (G.nodes univ).Reduced (r+h+h)) (eq : D.live.card+1 = v) :
    ∃ u, Cleared.Round A (charges h w) G D (tailSet (r+h) h) u := by
  have z := s.cleared.edges
  rw [tail_card] at z
  exact s.cleared.widths fit s.coherent (even w) (red.positive (by omega))

theorem moved (fit : G.Fits D) (path : G.Paths D)
    (step : Cleared.Round A (charges h w) G D (tailSet (r+h) h) u) :
    Sheet L w J A (G.move D u) :=
  ⟨s.basis,s.extension,s.neat,step.weak s.cleared fit s.coherent (even w),
    (step.lower fit).trans s.attained,s.nest.moved _ _,preserve path s.coherent (step.legal fit)⟩

theorem progress (wide : 5*r < 2*h) (fit : G.Fits D) (path : G.Paths D)
    (red : (G.nodes univ).Reduced (r+h+h)) (eq : D.live.card+1 = v)
    (step : Cleared.Round A (charges h w) G D (tailSet (r+h) h) u)
    (q : Sweep A (G.move D u) B f g)
    (res : (G.move D u).Respects (retained B) ρ)
    (simp : ((G.move D u).fold ρ).Simple (retained B)) :
    let M := swept A (G.move D u) B f g
    let P := ((G.move D u).fold ρ).reindex (glue f g)
    Compact L w J M P ∧ k ≤ h ∧ depth (P.live.card+1) < depth (D.live.card+1) := by
  have a := s.moved fit path step
  have del := s.neat.swept a.weak q.cross
  obtain ⟨α,b,t⟩ := step.shrink s.cleared fit path del (s.many wide fit red eq)
  have small := simp.minimal res b
  refine ⟨q.update a res simp,by have := q.size; omega,depth_lt (by omega) ?_⟩
  change 64*(((G.move D u).fold ρ).live.card+1) ≤ _
  omega

end NR53.Compact
