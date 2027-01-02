import NR15.Root.PipeLight

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Pipe
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {F : Type} [Field F] {P Q R V H G S T D E : Finset ℕ}
  {i j k l m n : ℕ} {r : ℕ → ℕ}
  {A B C Y : Columns F} {a b c d u v x y : Col F}
open Hall Gate NR15.Root.Port
variable {g g₀ : Gate.Board} {D₀ D₁ : Factors F} {mask : Mem Bool} {t : Gate.Tape}

def upper (A : Columns F) : Columns F :=
  fun j i => if i < j then A j i else 0

theorem upper_spark (p : Hall.Light R V (upper A) H) : Spark R V A H := by
  refine ⟨p.sub,p.base,fun j m => ⟨?_,?_⟩⟩
  · intro v
    obtain ⟨i,u,h⟩ := p.lit _ (mem_inter.mpr ⟨m,v⟩)
    have e : i < j := by_contra fun n => h (ite_eq_right n)
    exact ⟨i,u,e,fun t => h ((ite_eq_left e).trans t)⟩
  rintro ⟨i,u,e,t⟩
  by_contra n
  have h := p.quiet _ m n _ u
  rw [upper,ite_eq_left e] at h
  exact t h

theorem reached_row (w : Gate.Reached g D₀ i) : i ∈ rows g := by
  cases w with
  | source p _ => exact p
  | step _ a _ => exact Gate.sub _ a

theorem lamp (s : Gate.Settled g D₀ mask) : i ∈ rows (keep g mask) ↔ Gate.Reached g D₀ i := by
  rw [Gate.row]
  exact ⟨fun e => (s _).mp e.2,fun e => ⟨(Gate.row.mp (reached_row e)).1,(s _).mpr e⟩⟩

theorem lit (s : Gate.Settled g D₀ mask) :
    Hall.Light (rows g) (cols g) (Gate.axis g D₀) (rows (keep g mask)) := by
  refine ⟨fun _ m => reached_row ((lamp s).mp m),?_,?_,?_⟩
  · intro i v
    obtain ⟨m,n⟩ := mem_sdiff.mp v
    exact (lamp s).mpr (.source m (lt_of_not_ge fun e => n (Gate.col.mpr ⟨m,e⟩)))
  · intro i m n j p
    exact by_contra fun e => n ((lamp s).mpr (.step ((lamp s).mp p) m e))
  intro j m
  obtain ⟨u,v⟩ := mem_inter.mp m
  cases (lamp s).mp v with
  | source _ e => exact (e.not_ge (Gate.col.mp u).2).elim
  | step k _ e => exact ⟨_,(lamp s).mpr k,e⟩

theorem light_of (w : Table R V r (upper A) (Gate.axis g D₀)) (a₀ : rows g = plus r R)
    (b₀ : cols g = plus r V) (s : Gate.Settled g D₀ mask) :
    let H := rows (keep g mask) ∩ R
    plus r H = rows (keep g mask) ∧ Spark R V A H := by
  have y := lit s
  rw [a₀,b₀] at y
  exact ⟨w.cover y,upper_spark (w.light y)⟩

end NR15.Root.Pipe
