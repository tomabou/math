import NR15.Root.Reached

/-! Two-probe transfer through a rank-one interface. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag
open NR53 NR53.Skew Matrix Finset Schur
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I}
  
  {S T Q U : Finset I}


variable {ρ : I → ℕ}
  {f g c d a b x y z w p q : I → F} {r s t : F} {i j : I}

open DNS.Spine DNS
variable {D E : Finset T} {u v w₀ : ↥T → F} {o : AllOrNone h T}
  {a₀ : ∀ i, h (h i) = h i}

theorem cast_sdiff (D E : Finset T) : castOut (D \ E) = castOut D \ castOut E := by
  ext i
  by_cases mi : i ∈ T
  · let j : T := ⟨i,mi⟩
    change j.val ∈ castOut _ ↔ j.val ∈ castOut _ \ castOut _
    rw [mem_sdiff,mem_out,mem_out,mem_out,mem_sdiff]
  exact iff_of_false (fun b => mi (sub_out _ b))
    (fun b => mi (sub_out _ (mem_sdiff.mp b).1))

theorem Reached.lift (s : Stars K h)
    {L : List (Section T F)}
    (a : Reached (within T K) (owner o s.idem) univ (cut T c) D L E) :
    Reached K h T c (castOut D) (L.map Section.lift) (castOut E) := by
  induction a with
  | stop S z =>
    refine .stop _ ?_
    intro i m
    obtain ⟨w,q,rfl⟩ := mem_image.mp m
    exact z _ q
  | @head S T b L v m p l t ih =>
    rw [List.map_cons]
    refine .head (v.lift o s) (by rw [Section.lift_axes]; exact image_mono _ m)
      (Section.lift_space o s p) ?_ ?_
    · rw [Section.lift_axes,← cast_sdiff]
      exact Section.lift_later l
    rwa [Section.lift_axes,← cast_sdiff]

theorem begin_m1 (s : Stars K h) (o : AllOrNone h T) (c : I → F) :
    ∃ L U, Reached K h T c T L U := by
  obtain ⟨l,b,g⟩ := available (s.restrict o) (cut T c)
  exact ⟨l.map Section.lift,castOut b,by simpa only [cast_full] using g.lift s⟩

theorem mouth (s : Stars K h) (o : AllOrNone h T) (m : ∃ i ∈ T, c i ≠ 0) :
    Mouth K h T c := by
  obtain ⟨L,U,v⟩ := begin_m1 s o c
  cases v with
  | stop S z =>
    obtain ⟨i,y,t⟩ := m
    exact (t (z _ y)).elim
  | head b g n q _ => exact ⟨_,g,_,n,b.barrier s,q⟩

def Exit (K : Matrix I I F) (S T : Finset I) :=
  ∃ i ∈ T, ∃ j ∈ S, K i j ≠ 0

theorem exit_row (e : End S c p) (l : Later K (slice S c) T)
    (v : Exit K S T) (a : Alt K) (m : Disjoint S T) :
    ∃ d, Cross K S T c d ∧ ∃ i ∈ T, d i ≠ 0 := by
  let d := K *ᵥ p
  have q : Cross K S T c d := by
    refine ⟨a,m,?_⟩
    intro i u j t
    have z := l _ (e.correction (on_axis t)) _ u
    rw [dotProduct_sub,dotProduct_smul,dot_axis,dot_axis,smul_eq_mul,sub_eq_zero,mul_comm] at z
    exact z
  obtain ⟨i,u,j,y,h⟩ := v
  rw [q.entry _ u _ y] at h
  exact ⟨d,q,i,u,(mul_ne_zero_iff.mp h).1⟩

end NR15.Root.Flag
