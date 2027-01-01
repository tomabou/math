import FastLDMI.Arms.ScanResponse

/-! # Ordinary-pair interpretation of the scan result -/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.ScanView
open Polar Scan

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {D : Data V K}
    {R : State V K} {i j : V} {r : V → K} {M : Model D} (q : R.Closed M)
include q

theorem silent (b : Binary D.hub) (m : i ∈ roots R) (a : ¬R.detects r) :
    (site D R i).off r := by
  have z : R.Silent (RingHom.id K) r := by
    intro j n
    change r ⬝ᵥ R.vector j = 0
    rw [State.vector_dot]
    exact not_not.mp (fun e => a ⟨j,n,e⟩)
  cases e : R.mode i with
  | off => exact ((mem_roots.mp m).2 e).elim
  | pin => exact (pin_off q b m e).mpr (q.silent_pin z e)
  | full =>
    intro j h
    have g := mem_site.mp h
    have d : r j = r (R.tag j) * R.label D j :=
      q.prop_at z ((mode_eq g m).trans e)
    rw [g] at d; simpa [site,e] using d

theorem quiet (b : Binary D.hub) (n : 0 < R.stamp i)
    (p : (site D R (R.tag i)).off r) : R.readout r i = 0 := by
  have m := root_of_active q (q.valid.eligible n).active
  have g := (State.has_tag (q.valid.shape.fix i)).1
  rw [State.readout]
  rcases q.valid.eligible n with ⟨z,w⟩|⟨z,_⟩
  · have k := (pin_off q b m (g.trans z)).mp p
    rw [q.valid.shape.alone z,w] at k
    rw [q.valid.shape.unmoved (by rw [z]; decide),k,zero_mul,sub_zero]
  have y := q.valid.local_col n
  have a := p i (mem_site.mpr rfl)
  have c := p _ (mem_site.mpr y)
  simp only [site,g,z,reduceCtorEq,if_false] at a c
  rw [a,c,q.valid.label_col n z]
  ring

theorem detects (b : Binary D.hub) :
    R.detects r ↔ ∃ i ∈ roots R, ¬(site D R i).off r := by
  constructor
  · rintro ⟨j,n,u⟩
    exact ⟨_,root_of_active q (q.valid.eligible n).active,fun g => u (quiet q b n g)⟩
  rintro ⟨i,m,n⟩
  exact not_not.mp (fun g => n (silent q b m g))

theorem pin_power (c : Clean D.hub D.B univ)
    (m : i ∈ roots R) (p : R.mode i = .pin) (e : ¬ (site D R i).off r) :
    hit D.hub D.B (site D R i).zone (site D R i).normal r := by
  have h := (mem_site (D := D)).mpr (mem_roots.mp m).1
  have w := in_whole q i
  have a := c.broken (subset_univ _) w ⟨i,h⟩
  refine ⟨_,Subset.rfl,w,a.test.mpr ?_⟩
  intro z k l g
  have j : z i = 0 := by simpa [site,p] using l
  have u : r (D.hub i) ≠ 0 := fun f => e ((pin_off q c.binary m p).mpr f)
  have d : z (D.hub i) = 0 := by
    rw [dotProduct,sum_eq_single_of_mem (D.hub i) (mem_univ _)] at g
    · exact (mul_eq_zero.mp g).resolve_left u
    intro x _ n
    by_cases y : x ∈ (site D R i).zone
    · rw [(pin_case q c.binary p m y).resolve_right n,j,mul_zero]
    rw [k.1 _ y,mul_zero]
  ext x
  by_cases y : x ∈ (site D R i).zone
  · rcases pin_case q c.binary p m y with hi|hi
    · exact hi.symm ▸ j
    exact hi.symm ▸ d
  exact k.1 _ y

omit q
variable {a : Proper D} (u₀ : R.Closed a.model)
include a u₀

theorem full_power (b : Binary D.hub)
    (m : i ∈ roots R) (p : R.mode i = .full) (e : ¬ (site D R i).off r) :
    hit D.hub D.B (site D R i).zone (site D R i).normal r := by
  let F := u₀.valid.frame
  have test : Star.Pass D.hub (F.inside D.B) (F.cut i (R.label D)) (F.cut i r) := by
    apply (u₀.internal_iff a p _).mpr
    rw [Star.Frame.cut_cut,← u₀.detects_iff a]
    rw [detects u₀ b]
    refine ⟨i,m,?_⟩
    have z := (mem_roots.mp m).1
    intro l
    apply e
    intro j u
    simpa [Star.Frame.cut,F,State.Valid.frame,(mem_site.mp u).trans z.symm,
      pivot_site,z,mem_site.mp u] using l j u
  refine local_hit b (in_whole u₀ i) ?_ ?_ ?_ test
  · intro x u y v
    have g := mem_site.mp u
    exact if_pos ⟨(mem_site.mp v).trans g.symm,(mode_eq g m).trans p⟩
  · intro x u
    have g := (mem_site.mp u).trans (mem_roots.mp m).1.symm
    refine ⟨(if_pos g).trans ?_,if_pos g⟩
    simp [site,p]
  intro x u
  have g : R.tag x ≠ R.tag i := fun n => u (mem_site.mpr (n.trans (mem_roots.mp m).1))
  exact ⟨if_neg g,if_neg g,fun j t => if_neg fun b =>
    g (b.1.symm.trans ((mem_site.mp t).trans (mem_roots.mp m).1.symm))⟩

theorem active (c : Clean D.hub D.B univ) (m : i ∈ roots R) :
    (site D R i).Active D.hub D.B := by
  refine ⟨in_whole u₀ i,mem_site.mpr (mem_roots.mp m).1,normal_one u₀ m,?_⟩
  intro r e
  cases p : R.mode i with
  | off => exact ((mem_roots.mp m).2 p).elim
  | pin => exact pin_power u₀ c m p e
  | full => exact full_power u₀ c.binary m p e

theorem network (c : Clean D.hub D.B univ) :
    Network D.hub D.B univ (site D R) (roots R) := by
  refine ⟨c,fun _ _ => subset_univ _,fun _ => active u₀ c,?_,
    fun _ m _ n => orth u₀ c.binary m n⟩
  intro i m j n e
  exact disjoint_left.mpr fun _ x y => e ((mem_site.mp x).symm.trans (mem_site.mp y))

end FastLDMI.Arms.ScanView
