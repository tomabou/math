import FastLDMI.Rebuild.Transfer

/-!
# Simultaneous normalization of a selected plane

Choose an optimal chart and remove its alternating graph. The new
price at a position is the negative of the weight selected in that
chart. One occupied flat coordinate becomes the new hub.
-/

open Matrix Finset Sum LDMI
open scoped Matrix symmDiff
namespace FastLDMI.Polar
noncomputable section
variable {V K : Type} [Field K] [Fintype V] [DecidableEq V]
  {P : Rep V K} {A : Matrix V V K} {q : V → ℤ}
  {h i : V} {J : Finset V} {w l : ℤ}

def glide (A : Matrix V V K) : Change V K := fromBlocks 1 A 0 1

theorem glide_mv (A : Matrix V V K) (x : H V → K) :
    glide A *ᵥ x = Sum.elim (pos x + A *ᵥ mom x) (mom x) := by
  simp [glide,fromBlocks_mulVec,pos,mom]

theorem glide_iso (a : Alt A) : Iso (glide A) := by
  constructor
  · apply IsUnit.of_mul_eq_one _ (b := (glide (-A)).det)
    rw [← det_mul]; simp [glide,fromBlocks_multiply]
  intro x
  rw [glide_mv]
  change (pos x + A *ᵥ mom x) ⬝ᵥ mom x = _
  rw [add_dotProduct,dotProduct_comm (A *ᵥ mom x),Star.alternating a,add_zero]
  rfl

theorem glide_preserves (a : Alt A) (u : Respects q (-q) A) :
    Preserves q q (glide A) := by
  refine ⟨glide_iso a,?_⟩
  rintro (i|i) (j|j) n
  · exact Respects.one q n
  · exact u n
  · exact (n rfl).elim
  · exact Respects.one (-q) n

omit [Fintype V] [DecidableEq V] in
theorem alt_neg (a : Alt A) : Alt (-A) := by
  constructor
  · intro j; simp [a.diag]
  · intro j k; simp [a.skew j k]

def straight (P : Rep V K) (J : Finset V) : Change V K :=
  glide (-(slope P J)) * turn K J

omit [Fintype V] in
theorem flip_scale (q : V → ℤ) (J : Finset V) : flipPrice q J = -scale q J := by
  ext i; by_cases e : i ∈ J <;> simp [scale,price,spot,flipPrice,e]

omit [Fintype V] in
theorem Single.flip (d : Single h J i) (q : V → ℤ) (l : ℤ) :
    flipPrice (grow q h l) J = grow (flipPrice q J) i l := by
  rw [flip_scale,flip_scale]
  ext j; rw [grow,Pi.neg_apply,Pi.neg_apply,d.grow_at]
  split <;> omega

theorem Peak.straight (u : Peak P q J) (p : Plane P) :
    Preserves (flipPrice q J) q (Polar.straight P J) := by
  refine Preserves.mul (glide_preserves (alt_neg (u.showAt.alt p)) ?_) (turn_preserves ..)
  rw [flip_scale,neg_neg]
  exact (u.allowed p).neg

theorem straight_vec (P : Rep V K) (J : Finset V) (x : H V → K) :
    straight P J *ᵥ x = Sum.elim (bot J x - slope P J *ᵥ top J x) (top J x) := by
  rw [straight,← mulVec_mulVec,glide_mv,← mom_eq,← pos_eq,turn_top,turn_bot,
    show (∅ : Finset V) ∆ J = J from by ext; simp [mem_symmDiff],neg_mulVec,sub_eq_add_neg]

theorem straight_graph (s : Shows P J) (p : Plane P) :
    Same (straight P J * P) (graph ∅ 0) := by
  have a : Iso (straight P J) := (glide_iso (alt_neg (s.alt p))).mul (turn_iso ..)
  apply Same.symm
  apply Same.eq_of_on (a.map p) (coord_plane _)
  rintro _ ⟨x,rfl⟩
  have t := Same.norm s
  rw [s.norm_graph] at t
  have y := (graph_on ..).mp ((t.on_iff _).mp (show On P _ from ⟨x,rfl⟩))
  rw [graph_on,zero_mulVec,pos_eq,← mulVec_mulVec,straight_vec,y,sub_self]; rfl

theorem simultaneous (p : Plane P) (u : Under P q w) (e : Even P)
    (a : 0 < l) (j : Shows P J) (x : score (grow q h l) J = w + shift V l) :
    ∃ i, Single h J i ∧ Along (flipPrice q J) i q h l (straight P J) := by
  obtain ⟨y,i,d⟩ := (achieves_grow u e a j).mp x
  have t : Peak P q J := ⟨j,by rw [y]; exact u⟩
  have b : Peak P (grow q h l) J := ⟨j,by rw [x]; exact u.grow e _ a.le h⟩
  exact ⟨i,d,t.straight p,by rw [← d.flip]; exact b.straight p⟩

theorem straight_row (d : Single h J i) (s : Shows P J) (p : Plane P) (x : H V → K) :
    pos (straight P J *ᵥ x) i =
      polar (put (flat h) (stem i (slope P J)) 0) x := by
  have y := stem_on d (s.alt p)
  obtain ⟨z,hz⟩ := y
  have f : z = Star.unitVec K i := by
    have b := congrArg (top J) hz
    rw [graph_vec,top_put] at b
    rw [b]
    ext j; rw [d.top_at,X,Y,top_put,bot_put,stem_cell,Star.delta]
    by_cases e : i = j
    · subst j; simp [(s.alt p).diag]
    · simp [e,Ne.symm e]
  rw [← hz,f,polar_eq J,graph_vec,top_put,bot_put,Star.alternate (s.alt p),
    Star.unit_dot,Star.unit_dot,straight_vec]
  change (bot J x - slope P J *ᵥ top J x) i = _
  rw [Pi.sub_apply,sub_eq_add_neg]

end
end FastLDMI.Polar
