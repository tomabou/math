import FastLDMI.Wave.Dock

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Wave
open Arms Dag TJ TJ.Cull
noncomputable section

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {A L J U R Z : Finset I} {φ ψ ξ : I → I} {C : Board I K}
    {ρ η τ : I → K} {i j k p : I}
    {P Q : Script I K} {S : List (Script I K)} {T : List (I × I)}
    {o : Order I} {n : ℕ}

variable {b : Bool} {x : Column I K} {c : K}


variable (w : Dock C A p k) (n₀ : New A k x b)
include w n₀

theorem insert_base (ρ : I → K) (c : K) :
    Base (view (symbols (put C k x)) (next k ρ c)) (step k A b) univ := by
  refine ⟨?_,subset_univ _,?_,?_⟩
  · intro i j h
    by_cases d : i = k
    · subst i
      obtain rfl := le_antisymm h (w.last j)
      rw [put_self];exact n₀.last
    rw [put_eq d]
    exact w.base.upper i j h
  · intro i a
    rcases mem_step.mp a with e|⟨rfl,d⟩
    · rw [put_eq (w.ne e)]
      rcases w.base.active _ e with z|⟨j,m,z⟩
      · exact .inl z
      exact .inr ⟨j,sub_step m,z⟩
    rw [put_self]
    rcases n₀.on d with z|⟨j,m,z⟩
    · exact .inl z
    exact .inr ⟨j,sub_step m,z⟩
  intro i _ a
  by_cases d : i = k
  · subst i;rw [put_self]
    exact n₀.off (Bool.eq_false_iff.mpr (fun r => a (mem_step.mpr (.inr ⟨rfl,r⟩))))
  rw [put_eq d]
  exact w.base.special _ (mem_univ _) (fun e => a (sub_step e))

omit n₀

theorem insert_root (r : i ∈ roots A φ) :
    i ∈ roots (step k A b) (plug k φ) := by
  obtain ⟨e,v⟩ := mem_roots.mp r
  exact mem_roots.mpr ⟨sub_step e,(plug_eq (w.ne e)).trans v⟩

theorem color_left (v : i ∈ A) (r : j ∈ color A φ (φ i)) :
    j ∈ color (step k A b) (plug k φ) (plug k φ i) := by
  obtain ⟨e,y⟩ := mem_color.mp r
  exact mem_color.mpr ⟨sub_step e,by rw [plug_eq (w.ne e),plug_eq (w.ne v),y]⟩

theorem last_zero (i) : C.2 i k = 0 := w.base.upper i k (w.last i)

include n₀

theorem inflate (g : On C A k ρ L φ) (c : K) :
    Paint (view (symbols (put C k x)) (next k ρ c))
      (step k A b) (insert k L) (plug k φ) ∧
    Fade (view (symbols (put C k x)) (next k ρ c)) univ (insert k L) := by
  have u := insert_base w n₀ ρ c
  refine ⟨⟨u.trim (subset_univ _) ?_,?_,?_,?_⟩,subset_univ _,?_⟩
  · intro i v
    rcases mem_step.mp v with a|⟨rfl,_⟩
    · exact mem_insert_of_mem (g.paint.sub a)
    exact mem_insert_self ..
  · intro i v
    rcases mem_step.mp v with a|⟨rfl,_⟩
    · rw [plug_eq (w.ne a)]
      exact insert_root w (g.paint.fixed _ a)
    rw [plug_self];exact mem_roots.mpr ⟨v,plug_self⟩
  · intro i v
    rcases mem_step.mp v with a|⟨rfl,_⟩
    · rw [plug_eq (w.ne a)];exact g.paint.earlier _ a
    rw [plug_self]
  · intro i v
    rcases mem_step.mp v with a|⟨rfl,_⟩
    · obtain ⟨d,u₁,u₂,u₃⟩ := g.paint.entry _ a
      rw [put_eq (w.ne a),plug_eq (w.ne a),
        put_eq (w.ne (mem_roots.mp (g.paint.fixed _ a)).1)]
      refine ⟨d,u₁,u₂,fun j n => ?_⟩
      obtain ⟨z,y⟩ := mem_sdiff.mp n
      rcases mem_insert.mp z with rfl|z
      · change C.2 _ _ = d * C.2 _ _
        rw [last_zero w,last_zero w,mul_zero]
      exact u₃ j (mem_sdiff.mpr ⟨z,fun d => y (by
        rw [←plug_eq (φ := φ) (w.ne a)]
        exact color_left w a d)⟩)
    rw [plug_self]
    exact Ratio.refl _ _
  intro i e n
  rw [put_eq (fun a => n (mem_insert.mpr (.inl a)))]
  exact g.fade.gone _ e (fun a => n (mem_insert_of_mem a))


end
end FastLDMI.Wave
