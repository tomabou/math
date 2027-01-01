import FastLDMI.Star.Diagonal

/-!
# The components form an orthogonal direct sum

The ambient space can have unused coordinates. Reachability there is
identically zero. The source and the response directions in a different
component give zero against every reachable direction in a component.
-/

open Matrix LDMI Finset
open scoped Matrix Classical
namespace FastLDMI.Star.System

noncomputable section
variable {V F : Type} [Fintype V] [DecidableEq V] [Field F]
  {S : System V F} {i j k : V} {u v : V → F}

def Reach (S : System V F) (x : V → F) := ∃ a, S.Z a ∧ S.M *ᵥ a = x

theorem Reach.annihilate (h : S.Reach v) : S.c ⬝ᵥ v = 0 := by
  obtain ⟨a,z,rfl⟩ := h
  rw [dotProduct_mulVec,← mulVec_transpose]
  exact z.kills_y

theorem Reach.lower (h : S.Reach v) (d : Parameters S)
    (c : ∀ j, (d.diff j).vec u = 0) (eq : u ⬝ᵥ S.w = 0) : u ⬝ᵥ v = 0 := by
  obtain ⟨a,z,rfl⟩ := h
  exact z.lower d c eq

theorem Reach.zero (S : System V F) : S.Reach 0 := ⟨_,Z.zero S,mulVec_zero _⟩

theorem Reach.add (h : S.Reach u) (g : S.Reach v) : S.Reach (u+v) := by
  obtain ⟨a,u',rfl⟩ := h
  obtain ⟨b,v',rfl⟩ := g
  exact ⟨_,u'.add v',mulVec_add ..⟩

theorem Reach.smul (h : S.Reach v) (t : F) : S.Reach (t • v) := by
  obtain ⟨a,z,rfl⟩ := h
  exact ⟨_,z.smul t,mulVec_smul ..⟩

theorem Reach.local_iff (b : Blocks S) (d : Parameters S) :
    S.Reach v ↔ S.Z (b.N *ᵥ v) := by
  constructor
  · rintro ⟨a,z,rfl⟩; exact b.to_local d z
  · intro h
    simpa only [Reach,b.HN] using (show S.Reach (S.H *ᵥ b.N *ᵥ v) from b.to_global d h)

theorem Reach.proj (h : S.Reach v) (b : Blocks S) (d : Parameters S) (i : V) :
    S.Reach (S.pr i v) := by
  rw [local_iff b d,b.N_pr]
  exact ((local_iff b d).mp h).proj d i

theorem Reach.output (b : Blocks S) (d : Parameters S) : S.Reach S.w := by
  rw [local_iff b d]
  refine Z.of_proj (fun i => ?_)
  by_cases g : S.Hot i
  · rw [← b.N_pr]; exact b.local_w d g
  · have h : S.pr i (b.N *ᵥ S.w) = S.pr i S.w :=
      pr_congr fun _ e => b.N_zero (mt (e.hot d).mpr g) _
    rw [h]
    exact (Z.w S).proj d i

theorem Reach.cold (h : S.Reach v) (d : Parameters S) (g : ¬ S.Hot i)
    (ne : i ≠ S.hub i) : v i = 0 := by
  obtain ⟨a,z,rfl⟩ := h
  have x := (z.cold_image d g).cold d (not_ne_iff.mp g) ne
  rwa [pr_same] at x

theorem Reach.frozen (h : S.Reach v) (d : Parameters S)
    (z : ∀ j, S.hub j = i → S.y j = 0) (fixed : S.hub i = i) : v i = 0 := by
  obtain ⟨a,g,rfl⟩ := h
  have cold : ¬S.Hot i := fun b => b (z _ (S.fixed i |>.trans fixed))
  have x := (g.cold_image d cold).frozen d z fixed
  rwa [pr_same] at x

theorem Reach.passive (h : S.Reach v) (d : Parameters S)
    (z : S.y i = 0) : (S.B *ᵥ v) i = 0 := by
  obtain ⟨a,g,rfl⟩ := h
  rw [← P_vec]; exact g.passive d z


private theorem cross_eq (d : Parameters S) (hot : S.Hot i)
    (inc : S.pr i u = u) (out : S.pr i (S.M *ᵥ v) = 0) :
    (S.H *ᵥ u) ⬝ᵥ S.P *ᵥ v = u ⬝ᵥ S.P *ᵥ (v - S.pr i v) := by
  have loc := pr_H d hot u
  rw [inc,← H_pr,inc,M_vec,pr_add,inc] at loc
  rw [M_vec,pr_add,← L_pr,add_eq_zero_iff_eq_neg] at out
  rw [loc,add_dotProduct,pr_dot, dotProduct_comm (_ *ᵥ S.P *ᵥ u),
    alternate S.altL, mulVec_sub,dotProduct_sub,out,
    mulVec_neg,dotProduct_neg,alternate S.altP u (S.L *ᵥ _)]
  simp [dotProduct_comm (S.P *ᵥ u),sub_eq_add_neg]

theorem Reach.cross (h : S.Reach u) (g : S.Reach v) (b : Blocks S)
    (d : Parameters S) (inc : S.pr i u = u) (out : S.pr i v = 0) :
    u ⬝ᵥ S.B *ᵥ v = 0 := by
  by_cases hot : S.Hot i
  · have z := (local_iff b d).mp h
    have inz : S.pr i (b.N *ᵥ u) = b.N *ᵥ u := by rw [← b.N_pr,inc]
    obtain ⟨w,gw,rfl⟩ := g
    rw [← P_vec,← b.HN u,cross_eq d hot inz out]
    obtain ⟨t,eq⟩ := (gw.sub (gw.proj d i)).across d hot (by rw [pr_sub,pr_pr,sub_self])
    have dd (x : V → F) : (b.N *ᵥ u) ⬝ᵥ x = (b.N *ᵥ u) ⬝ᵥ S.pr i x := by
      rw [← pr_dot,inz]
    rw [dd,eq,dotProduct_smul,← dd S.y,dotProduct_comm,z.kills_y,smul_zero]
  refine sum_eq_zero fun j _ => ?_
  by_cases near : S.Near i j
  · have f := mt (near.hot d).mpr hot
    by_cases e : j = S.hub j
    · have z : S.y j = 0 := by rw [e]; exact not_ne_iff.mp f
      rw [g.passive d z,mul_zero]
    rw [h.cold d f e,zero_mul]
  · have e : u j = 0 := by rw [← inc]; exact pr_out near _
    rw [e,zero_mul]

end
end FastLDMI.Star.System
