import FastLDMI.Gale.Calm

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Gale
open Arms Polar Port
noncomputable section

variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h q : V → V} {B : Matrix V V K} {s t u d z H : Finset V}
    {f g a b w x y : V → K} {i j k : V} {A X Y : Site V K}
    {L P R : List (Site V K)}

open Scan Arms.ScanView
variable {D : Data V K} {T : State V K} {M : Model D} {r v : V → K}
/-- Pins are permitted only at an ordinary pair. -/
structure Fine (D : Data V K) (T : State V K) : Prop where
  fix : ∀ i, D.hub (D.hub i) = D.hub i
  pair : ∀ {i j}, T.mode i = .pin → i ∈ roots T → j ∈ (site D T i).zone →
    j = i ∨ j = D.hub i

variable (valid : T.Closed M)
include valid
theorem pin_off (b : Fine D T) (m : i ∈ roots T) (p : T.mode i = .pin) :
    (site D T i).off v ↔ v (D.hub i) = 0 := by
  have g := (valid.valid.shape.pin p).1
  have z := (mem_roots.mp m).1
  rw [z] at g
  have y : D.hub i ∈ (site D T i).zone :=
    mem_site.mpr ((valid.valid.shape.star i).trans z)
  constructor
  · intro e; simpa [site,p,Star.delta,g] using e _ y
  intro h j n
  rcases b.pair p m n with rfl|rfl
  · rw [pivot_site,normal_one valid m,mul_one]
  simp [site,p,h,g]

theorem incoming (b : Fine D T) (m : i ∈ roots T)
    (g : valid.valid.frame.In (T.label D) v) : (site D T i).off v := by
  obtain ⟨z,w⟩ := mem_roots.mp m
  cases e : T.mode i with
  | off => exact (w e).elim
  | pin => exact (pin_off valid b m e).mpr (g.pin i e)
  | full =>
    obtain ⟨a,d⟩ := g.full i e
    have eq (j) (n : j ∈ (site D T i).zone) : v j = a * T.label D j := by
      have y := (mem_site.mp n).trans z.symm
      simpa [Star.Frame.cut,State.Valid.frame,y] using congrFun d j
    have u : v i = a := by
      rw [eq i (mem_site.mpr z),← z, valid.valid.label_one e,mul_one]
    intro j n
    rw [pivot_site,eq j n,u]
    simp [site,e]

theorem source (b : Fine D T) (m : i ∈ roots T) : (site D T i).off D.c :=
  incoming valid b m (valid.source (RingHom.id K))

theorem sleep (e : T.mode i = .off) : D.c i = 0 :=
  valid.off e (State.known_none T)

theorem output (b : Fine D T) (m : i ∈ roots T)
    (a : (site D T i).inside v) : valid.valid.frame.Out (T.label D) v := by
  have away (j) (n : T.mode j ≠ T.mode i) : v j = 0 :=
    a.1 j (fun l => n (mode_eq (mem_site.mp l) m))
  refine ⟨fun j e => away j (fun d => (mem_roots.mp m).2 (d.symm.trans e)),?_,?_⟩
  · intro j p f
    by_cases n : T.tag j = i
    · have w := (mode_eq n m).symm.trans p
      have r := b.pair w m (mem_site.mpr n)
      rcases r with rfl|rfl
      · simpa [site,w] using a.2
      exact (f (b.fix _)).elim
    exact a.1 j (mt mem_site.mp n)
  intro j w
  by_cases e : T.tag j = i
  · have d := (mode_eq e m).symm.trans w
    have eq : valid.valid.frame.cut j v = v := by
      ext k
      by_cases f : T.tag k = i
      · exact if_pos (f.trans e.symm)
      exact (if_neg (fun p => f (p.trans e))).trans (a.1 _ (mt mem_site.mp f)).symm
    rw [eq]
    simpa [site,d] using a.2
  have eq : valid.valid.frame.cut j v = 0 := by
    ext k
    by_cases f : T.tag k = T.tag j
    · exact (if_pos f).trans (a.1 _ (fun t => e (f.symm.trans (mem_site.mp t))))
    exact if_neg f
  rw [eq,dotProduct_zero]

theorem beyond (_m : i ∈ roots T)
    (a : (site D T i).inside v) (n : T.tag j ≠ i) :
    (valid.valid.across (RingHom.id K) *ᵥ v) j = (D.B *ᵥ v) j := by
  have eq : valid.valid.frame.cut j v = 0 := by
    ext k
    by_cases f : T.tag k = T.tag j
    · exact (if_pos f).trans (a.1 _ (fun t => n (f.symm.trans (mem_site.mp t))))
    exact if_neg f
  rw [State.Valid.across,sub_mulVec,Pi.sub_apply,Star.Frame.inside_vec,
      eq,mulVec_zero,Pi.zero_apply,ite_self,sub_zero]
  rfl

theorem orth (b : Fine D T) (m : i ∈ roots T) (n : j ∈ roots T) (d : i ≠ j) :
    (site D T i).orth (site D T j) D.B := by
  intro v a k e
  have inp := incoming valid b n (valid.cross (RingHom.id K) v (output valid b m a))
  have e₁ : T.tag k ≠ i := fun u => d (u.symm.trans (mem_site.mp e))
  have e₂ : T.tag j ≠ i := fun u => d (u.symm.trans (mem_roots.mp n).1)
  rw [pivot_site,← beyond valid m a e₁,← beyond valid m a e₂]
  exact inp _ e

theorem dormant (b : Fine D T) (m : i ∈ roots T)
    (a : (site D T i).inside v) (n : T.mode j = .off) : (D.B *ᵥ v) j = 0 := by
  have y : T.tag j ≠ i := fun e => (mem_roots.mp m).2 ((mode_eq e m).symm.trans n)
  rw [← beyond valid m a y]
  exact (valid.cross (RingHom.id K) v (output valid b m a)).off _ n



end
end FastLDMI.Gale
