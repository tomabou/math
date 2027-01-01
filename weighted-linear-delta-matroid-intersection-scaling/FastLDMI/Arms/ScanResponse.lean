import FastLDMI.Arms.Locate

/-! # The ordinary active sites exhaust all one-source responses -/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.ScanView
open Polar Scan

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {D : Data V K}
    {R : State V K} {i j : V} {v : V → K} {M : Model D} (q : R.Closed M)
include q

theorem pin_off (b : Binary D.hub) (m : i ∈ roots R) (p : R.mode i = .pin) :
    (site D R i).off v ↔ v (D.hub i) = 0 := by
  have g := (q.valid.shape.pin p).1
  have z := (mem_roots.mp m).1
  rw [z] at g
  have y : D.hub i ∈ (site D R i).zone :=
    mem_site.mpr ((q.valid.shape.star i).trans z)
  constructor
  · intro e; simpa [site,p,Star.delta,g] using e _ y
  intro h j n
  rcases pin_case q b p m n with rfl|rfl
  · rw [pivot_site,normal_one q m,mul_one]
  simp [site,p,h,g]

theorem incoming (b : Binary D.hub) (m : i ∈ roots R)
    (g : q.valid.frame.In (R.label D) v) : (site D R i).off v := by
  obtain ⟨z,w⟩ := mem_roots.mp m
  cases e : R.mode i with
  | off => exact (w e).elim
  | pin => exact (pin_off q b m e).mpr (g.pin i e)
  | full =>
    obtain ⟨a,d⟩ := g.full i e
    have eq (j) (n : j ∈ (site D R i).zone) : v j = a * R.label D j := by
      have y := (mem_site.mp n).trans z.symm
      simpa [Star.Frame.cut,State.Valid.frame,y] using congrFun d j
    have u : v i = a := by
      rw [eq i (mem_site.mpr z),← z, q.valid.label_one e,mul_one]
    intro j n
    rw [pivot_site,eq j n,u]
    simp [site,e]

theorem source (b : Binary D.hub) (m : i ∈ roots R) : (site D R i).off D.c :=
  incoming q b m (q.source (RingHom.id K))

theorem sleep (e : R.mode i = .off) : D.c i = 0 :=
  q.off e (State.known_none R)

theorem output (b : Binary D.hub) (m : i ∈ roots R)
    (a : (site D R i).inside v) : q.valid.frame.Out (R.label D) v := by
  have away (j) (n : R.mode j ≠ R.mode i) : v j = 0 :=
    a.1 j (fun l => n (mode_eq (mem_site.mp l) m))
  refine ⟨fun j e => away j (fun d => (mem_roots.mp m).2 (d.symm.trans e)),?_,?_⟩
  · intro j p f
    by_cases n : R.tag j = i
    · have w := (mode_eq n m).symm.trans p
      have r := pin_case q b w m (mem_site.mpr n)
      rcases r with rfl|rfl
      · simpa [site,w] using a.2
      exact (f (b.fix _)).elim
    exact a.1 j (mt mem_site.mp n)
  intro j w
  by_cases e : R.tag j = i
  · have d := (mode_eq e m).symm.trans w
    have eq : q.valid.frame.cut j v = v := by
      ext k
      by_cases f : R.tag k = i
      · exact if_pos (f.trans e.symm)
      exact (if_neg (fun p => f (p.trans e))).trans (a.1 _ (mt mem_site.mp f)).symm
    rw [eq]
    simpa [site,d] using a.2
  have eq : q.valid.frame.cut j v = 0 := by
    ext k
    by_cases f : R.tag k = R.tag j
    · exact (if_pos f).trans (a.1 _ (fun t => e (f.symm.trans (mem_site.mp t))))
    exact if_neg f
  rw [eq,dotProduct_zero]

theorem beyond (_m : i ∈ roots R)
    (a : (site D R i).inside v) (n : R.tag j ≠ i) :
    (q.valid.across (RingHom.id K) *ᵥ v) j = (D.B *ᵥ v) j := by
  have eq : q.valid.frame.cut j v = 0 := by
    ext k
    by_cases f : R.tag k = R.tag j
    · exact (if_pos f).trans (a.1 _ (fun t => n (f.symm.trans (mem_site.mp t))))
    exact if_neg f
  rw [State.Valid.across,sub_mulVec,Pi.sub_apply,Star.Frame.inside_vec,
      eq,mulVec_zero,Pi.zero_apply,ite_self,sub_zero]
  rfl

theorem orth (b : Binary D.hub) (m : i ∈ roots R) (n : j ∈ roots R) (d : i ≠ j) :
    (site D R i).orth (site D R j) D.B := by
  intro v a k e
  have inp := incoming q b n (q.cross (RingHom.id K) v (output q b m a))
  have e₁ : R.tag k ≠ i := fun u => d (u.symm.trans (mem_site.mp e))
  have e₂ : R.tag j ≠ i := fun u => d (u.symm.trans (mem_roots.mp n).1)
  rw [pivot_site,← beyond q m a e₁,← beyond q m a e₂]
  exact inp _ e

theorem dormant (b : Binary D.hub) (m : i ∈ roots R)
    (a : (site D R i).inside v) (n : R.mode j = .off) : (D.B *ᵥ v) j = 0 := by
  have y : R.tag j ≠ i := fun e => (mem_roots.mp m).2 ((mode_eq e m).symm.trans n)
  rw [← beyond q m a y]
  exact (q.cross (RingHom.id K) v (output q b m a)).off _ n

end FastLDMI.Arms.ScanView
