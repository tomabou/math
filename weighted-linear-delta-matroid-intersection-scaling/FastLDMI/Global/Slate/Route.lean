import FastLDMI.Global.Slate.Map

/-! # Local and ambient addresses obey all packet preconditions -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Slate
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay Depot
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C D : Finset V} {N H R γ β : ℕ} {h i j : V} {e : U → V} {g : W → V} {k b c : U} {r w : W}
    {φ : V → K}  {u : Record U K} 
    {a : Axis U} {ω : Axis W} {v : Axis V} {s : Slots U} {X Y : Info V K} {y z : V → K}
    {t : U → K}
    {l : List V} {C' : Finset V} {f : V → ℕ} {m : V → V} 
    {J F : Matrix U U K}  {n : ℕ}


     {B' : Finset V} {l₀ : ℤ} {j' : V} {k₀ : ℕ}
    {d : Depot.Grid V W} {t₀ : ℕ} {pool : List W} {r₀ : W → V}


theorem rim_length {u : List U} (sc : Span (inside C) e) (z : Rim u e m i) :
    u.length = C.card - (part C m i).card := by
  have b : u.toFinset.image e = C \ part C m i := by
    ext j
    constructor
    · intro v
      obtain ⟨k,w,rfl⟩ := mem_image.mp v
      exact mem_sdiff.mpr ⟨sc.mem k,fun p => (z.2 _).mp (List.mem_toFinset.mp w)
        (mem_part.mp p).2⟩
    intro v
    have p := mem_sdiff.mp v
    obtain ⟨k,rfl⟩ := sc.fill _ p.1
    exact mem_image.mpr ⟨k,List.mem_toFinset.mpr ((z.2 _).mpr fun t =>
      p.2 (mem_part.mpr ⟨p.1,t⟩)),rfl⟩
  rw [← List.toFinset_card_of_nodup z.1,← card_image_of_injective _ sc.inj,b,
    card_sdiff_of_subset (smaller ..)]

theorem point {ind : V → U} (sc : Span (inside C) e) (u : Function.LeftInverse ind e)
    (w : i ∈ C) : e (ind i) = i := by
  obtain ⟨i,rfl⟩ := sc.fill _ w
  exact congrArg e (u i)

set_option maxHeartbeats 250000 in
theorem route_ok (v : Axis V) (ω : Axis W) (a : Axis U)
    (sw : Stock γ d) (br : Branch P (inside C) h q M l₀ φ x L)
    (sc : Span (inside C) e) (best : Spoke.Top C x.m j) (ls : Types l C x.m) (z : U) :
    (route v ω a d C h x φ l₀ e z l j (Depot.level C)).Ensures
      (Routed γ d C h x φ l₀ j) (68+v.len*5+ω.len*92+a.len*84) := by
  unfold route
  apply Ensures.mono
  · apply (index_ok v a sc.inj z).then_do
    intro ind u
    apply Pulse.fixed (x:=ind h) rfl (le_refl 3)
    apply Pulse.fixed (x:=ind j) rfl (le_refl 3)
    apply local_read
    apply (rim_ok a v e x.m j).then_do
    intro rim r
    apply (Depot.extract_ok (d:=d) (C:=C) (m:=x.m) (h:=j) v ω).then_do
    intro pool p
    apply local_read;apply local_read
    apply Pulse.fixed (Spoke.gather_ok ..).1 (Spoke.gather_ok ..).2
    apply Pulse.fixed (Spoke.gather_ok ..).1 (Spoke.gather_ok ..).2
    have y := point sc u (mem_sons.mp best.1).1
    refine ⟨⟨⟨sc,u,point sc u br.center,?_,ls,?_,rfl,?_,?_⟩,rfl,rfl,rfl,y,p⟩,le_refl 11⟩
    · simp only [bind_val,ref_val];rw [y];exact best
    · simp only [bind_val,ref_val];rw [y];exact r
    · intro i;simp [sw.back (e i),u i]
    simp only [bind_val,ref_val]
    rw [rim_length sc r]
    exact p.enough sw (decrease br _)
  ring_nf;omega

end
end FastLDMI.Global.Slate
