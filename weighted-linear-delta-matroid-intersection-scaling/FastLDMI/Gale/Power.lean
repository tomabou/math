import FastLDMI.Gale.Sense

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Gale
open Arms Polar Port
noncomputable section

variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h q : V → V} {B : Matrix V V K} {s t u d z H : Finset V}
    {f g b w x y : V → K} {i j k : V} {A X Y : Site V K}
    {L P R : List (Site V K)}

open Scan Arms.ScanView
variable {D : Data V K} {T : State V K} {M : Model D} {r v : V → K}
variable (valid : T.Closed M)
include valid
theorem silent (b : Fine D T) (m : i ∈ roots T) (a : ¬T.detects r) :
    (site D T i).off r := by
  have z : T.Silent (RingHom.id K) r := by
    intro j n
    change r ⬝ᵥ T.vector j = 0
    rw [State.vector_dot]
    exact not_not.mp (fun e => a ⟨j,n,e⟩)
  cases e : T.mode i with
  | off => exact ((mem_roots.mp m).2 e).elim
  | pin => exact (pin_off valid b m e).mpr (valid.silent_pin z e)
  | full =>
    intro j h
    have g := mem_site.mp h
    have d : r j = r (T.tag j) * T.label D j :=
      valid.prop_at z ((mode_eq g m).trans e)
    rw [g] at d; simpa [site,e] using d

theorem quiet (b : Fine D T) (n : 0 < T.stamp i)
    (p : (site D T (T.tag i)).off r) : T.readout r i = 0 := by
  have m := root_of_active valid (valid.valid.eligible n).active
  have g := (State.has_tag (valid.valid.shape.fix i)).1
  rw [State.readout]
  rcases valid.valid.eligible n with ⟨z,w⟩|⟨z,_⟩
  · have k := (pin_off valid b m (g.trans z)).mp p
    rw [valid.valid.shape.alone z,w] at k
    rw [valid.valid.shape.unmoved (by rw [z]; decide),k,zero_mul,sub_zero]
  have y := valid.valid.local_col n
  have a := p i (mem_site.mpr rfl)
  have c := p _ (mem_site.mpr y)
  simp only [site,g,z,reduceCtorEq,if_false] at a c
  rw [a,c,valid.valid.label_col n z]
  ring

theorem detects (b : Fine D T) :
    T.detects r ↔ ∃ i ∈ roots T, ¬(site D T i).off r := by
  constructor
  · rintro ⟨j,n,u⟩
    exact ⟨_,root_of_active valid (valid.valid.eligible n).active,fun g => u (quiet valid b n g)⟩
  rintro ⟨i,m,n⟩
  exact not_not.mp (fun g => n (silent valid b m g))

theorem pin_power (c : Calm D.hub D.B univ) (b : Fine D T)
    (m : i ∈ roots T) (p : T.mode i = .pin) (e : ¬ (site D T i).off r) :
    sees D.hub D.B (site D T i).zone (site D T i).normal r := by
  have h := (mem_site (D := D)).mpr (mem_roots.mp m).1
  have w : Shape D.hub (site D T i).zone := by
    have r := (valid.valid.shape.pin p).1
    rw [(mem_roots.mp m).1] at r
    have a : D.hub i ∈ (site D T i).zone := in_whole valid _ i h _ (b.fix i)
    intro j n
    have t : D.hub j = D.hub i := by
      rcases b.pair p m n with rfl|rfl
      · rfl
      exact b.fix _
    rw [t]
    refine ⟨a,i,⟨h,rfl,r.symm⟩,?_⟩
    rintro k ⟨e,_,u⟩
    exact (b.pair p m e).resolve_right (fun g => u (by rw [g,b.fix]))
  have a := c.broken (subset_univ _) w ⟨i,h⟩
  refine ⟨_,Subset.rfl,w,a.test.mpr ?_⟩
  intro z k l g
  have j : z i = 0 := by simpa [site,p] using l
  have u : r (D.hub i) ≠ 0 := fun f => e ((pin_off valid b m p).mpr f)
  have d : z (D.hub i) = 0 := by
    rw [dotProduct,sum_eq_single_of_mem (D.hub i) (mem_univ _)] at g
    · exact (mul_eq_zero.mp g).resolve_left u
    intro x _ n
    by_cases y : x ∈ (site D T i).zone
    · rw [(b.pair p m y).resolve_right n,j,mul_zero]
    rw [k.1 _ y,mul_zero]
  ext x
  by_cases y : x ∈ (site D T i).zone
  · rcases b.pair p m y with hi|hi
    · exact hi.symm ▸ j
    exact hi.symm ▸ d
  exact k.1 _ y

omit valid
variable {a : Proper D} (u₀ : T.Closed a.model)
include a u₀

theorem full_power (b : Fine D T)
    (m : i ∈ roots T) (p : T.mode i = .full) (e : ¬ (site D T i).off r) :
    sees D.hub D.B (site D T i).zone (site D T i).normal r := by
  let F := u₀.valid.frame
  have test : Star.Pass D.hub (F.inside D.B) (F.cut i (T.label D)) (F.cut i r) := by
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
  refine sees.localize ?_ ?_ ?_ b.fix (in_whole u₀ i) test
  · intro x u y v
    have g := mem_site.mp u
    exact if_pos ⟨(mem_site.mp v).trans g.symm,(mode_eq g m).trans p⟩
  · intro x u
    have g := (mem_site.mp u).trans (mem_roots.mp m).1.symm
    refine ⟨(if_pos g).trans ?_,if_pos g⟩
    simp [site,p]
  intro x u
  have g : T.tag x ≠ T.tag i := fun n => u (mem_site.mpr (n.trans (mem_roots.mp m).1))
  exact ⟨if_neg g,if_neg g,fun j t => if_neg fun b =>
    g (b.1.symm.trans ((mem_site.mp t).trans (mem_roots.mp m).1.symm))⟩

theorem active (c : Calm D.hub D.B univ) (b : Fine D T) (m : i ∈ roots T) :
    Bright D.hub D.B (site D T i) := by
  refine ⟨in_whole u₀ i,mem_site.mpr (mem_roots.mp m).1,normal_one u₀ m,?_⟩
  intro r e
  cases p : T.mode i with
  | off => exact ((mem_roots.mp m).2 p).elim
  | pin => exact pin_power u₀ c b m p e
  | full => exact full_power u₀ b m p e



end
end FastLDMI.Gale
