import GMP.Panels.Decoder.Judge

namespace GMP.Panels.Decoder

open GMP.Graphic GMP.Small Finset
open scoped Classical

variable {p : ℕ} {x y z : Fin p} {v w : Fin (p+1)}
  {b c r : Bit} {u t f g : Fin p → Bit} {a d : Fin (p+1) → Bit}

namespace Fragment

variable (P : Fragment p)


variable {F : Forest P.D} {s : Store}

theorem lonely (R : Rep F s) (gen : P.Generator F x u)
    (only : ∀ i, P.eligible F i → i = x) (off : score f u ≠ 0)
    (ker : P.Kernel t) (orth : score f t = 0) : t = 0 := by
  by_cases z : P.marker t x = 0
  · exact P.determined R ker (fun i m => by rw [only i m,z])
  have both := P.together gen.homogeneous ker
  have matchAt (i) (m : P.eligible F i) : P.marker (u+t) i = 0 := by
    rw [P.marker_add,only i m,gen.exactAt x gen.active,nowhere _ z]
    simp [one,add_same_zero]
  have eq : u = t := by
    have e := P.determined R both matchAt
    exact funext fun i => (add_zero_iff _ _).mp (congrFun e i)
  exact (off (eq ▸ orth)).elim

theorem fallback (answer : P.Answer f u) (none : ∀ t, P.Kernel t → score f t = 0 → t = 0)
    (baseline : P.Sol f 1 u → P.Sol f 1 g) (orth : score f g = 0) : u = g := by
  obtain ⟨c,sol⟩ := answer.valid
  have one : c = 1 := by
    apply nowhere
    intro e
    have ker : P.Kernel u := by intro i; rw [sol i,e,zero_mul]
    exact answer.nonzero (none u ker answer.orthogonal)
  subst c
  have k := P.differ sol (baseline sol)
  have z := none _ k (by rw [score_add,answer.orthogonal,orth,add_zero])
  exact funext fun i => (add_zero_iff _ _).mp (congrFun z i)

theorem adjust (_off : score f u ≠ 0) (ker : P.Kernel u) (sol : P.Sol f 1 g) :
    P.Sol f 1 (tweak f u g) := by
  rw [tweak]
  split
  · exact sol
  exact P.carry sol ker


end Fragment
end GMP.Panels.Decoder
