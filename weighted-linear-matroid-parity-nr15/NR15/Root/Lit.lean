import NR15.Root.Records

/-! A component is a sink exactly at an unlit pin. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Path
open NR53 NR53.Skew NR53.Skew.Hubs Matrix Finset NR53.Front
variable {F H U : Type} [Field F] [DecidableEq F] [Fintype U] {n : ℕ}
  {D : Family F (Fin n) U} {R : Hubs D H} {E : R.Resolution} {g : Guide E}
  {k l : H} {i j : Fin n} {x : Data F} {u : Desk F}

variable (a : InputOK R x) (z : Shows (x,u) g)
include a z

theorem dim (b : unlit (marks (x,u)) (g.pin k).val) (d : ¬E.dark k)
    (out : j ∉ scope E k) (v) (m : space E k v) : D.B j ⬝ᵥ v = 0 := by
  apply vanish d j (g:=g) _ _ m
  intro i e r
  by_contra t
  have h : Throw g i j := ⟨r,fun p => out (mem_scope.mpr (marker.mp (p.symm.trans e))),t⟩
  have s := emit a z h
  rw [e] at s
  simp only [unlit,marks,Bool.and_eq_true] at b
  exact s.elim (fun g => g (of_decide_eq_true b.1)) (fun g => g (of_decide_eq_true b.2))

theorem dark_pin (d : ∀ i ∉ scope E k, ∀ v, space E k v → D.B i ⬝ᵥ v = 0) :
    unlit (marks (x,u)) (g.pin k).val := by
  have h (f) : record (x,u) f (g.pin k).val = 0 := by
    by_contra n
    obtain ⟨i,j,⟨q,t,m⟩,e⟩ := sound a z n
    have p : g.point i = g.pin k := Fin.ext e
    exact m (d _ (fun l => t (p.trans ((marker (g:=g)).mpr (mem_scope.mp l)).symm))
      _ (in_space q p))
  simp [unlit,marks,h]

variable [Fintype H] [DecidableEq H]

theorem existence (n₀ : NeutralFree D.B R.ofAxis R.hub) (q : R.NoInside D.B)
    (nz : D.c ≠ 0) :
    ∃ i : Fin n, rateAt (x,u) i.val ≠ 0 ∧ unlit (marks (x,u)) (markAt (x,u) i.val) := by
  obtain ⟨G,h,c⟩ := heads E
  have b : G.Nonempty := by
    obtain ⟨i,l⟩ := Function.ne_iff.mp nz
    obtain ⟨j,r,_⟩ := c _ (fun e => l (E.initial i e))
    exact ⟨j,r⟩
  obtain ⟨l,t,w⟩ := h.first n₀ q b
  refine ⟨R.hub l,?_⟩
  rw [z.speed,z.pin,motion,Guide.point,R.own]
  refine ⟨h.bright _ t,dark_pin a z ?_⟩
  intro j m v s
  by_cases d : E.dark (R.ofAxis j)
  · exact dark d (h.bright _ t) s
  obtain ⟨p,y,r⟩ := c _ d
  by_contra e
  have ne : l ≠ p := fun g => m (mem_scope.mpr (g.symm ▸ r))
  exact w _ y ⟨ne,j,mem_scope.mpr r,v,s,e⟩

end NR15.Root.Path
