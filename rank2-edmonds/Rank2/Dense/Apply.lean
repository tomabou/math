import Rank2.Dense.Separate
import Rank2.Program

/-! One total dense-input generator. All promises are about the
mathematical rank of the variable coefficients. No promise on the
unrestricted constant matrix, the field or any execution path. -/
set_option autoImplicit false
namespace Rank2.Audit.Dense
open Code Polynomial Synth

variable {n p m w : ℕ} {full : Bool} {K : Type} [Field K] [DecidableEq K]
    {a : Buffers n p m K} {P : ℕ[X]} {q : Rank2.Solver n p m}

def start (q : Rank2.Solver n p m) : Algorithm n p m :=
  if n = 0 ∨ p = 0 then .pair (.number 0) (.tab fun _ => .flag false)
  else .seq (separate n p m) q

def generate (s n p m : ℕ) (full : Bool) : Algorithm n p m :=
  start (program s n p m full)

theorem startup (hq : Normal.Simple (2+n+p+m) q) :
    Timed (2+n+p+m) (454*((m+1)*n*p)+3*extent n p m+q.longest) (start q) := by
  rw [start]
  split
  · refine ⟨.plain (.pair (.number (by omega)) (.mask (by omega) fun _ => .flag _)),?_⟩
    simp [longest,extent]
    omega
  · have h := (separate_timed (n:=n) (p:=p) (by omega) (by omega) m).seq
      (show Timed (2+n+p+m) q.longest q from ⟨.plain hq,le_rfl⟩)
    exact ⟨h.legal,h.cost.trans (by unfold extent;omega)⟩

structure Ordered (full : Bool) (a : Buffers n p m K) (y : ℕ × Support m) : Prop
    extends Correct full a y where
  least : full = true → ∀ t : Support m, maskedRank a t = fracRank (symbol a) →
    Support.Precedes y.2 t

omit [DecidableEq K] in
theorem Represents.ordered {x : Data n p m K} {y : ℕ × Support m}
    (hx : Represents a x) (hr : y.1 = Pencil.rank x (Support.all m))
    (hs : full = true → Pencil.Optimal x y.2 ∧ Pencil.Witness x y.1 y.2 ∧ Pencil.First x y.2) :
    Ordered full a y := by
  refine ⟨hx.correct hr (fun h => ⟨(hs h).1,(hs h).2.1⟩),fun h t ht => ?_⟩
  apply (hs h).2.2.least
  rwa [← hx.rankAt,hx.rank]

theorem start_correct (ha : Promise 2 a) (h : K → ℕ)
    (hq : ∀ x : Data n p m K, Answers full x (q.run h x) q.longest) :
    Ordered full a ((start q).run h a).val := by
  rw [start]
  split
  · next he =>
    have hl : Low none 0 a := fun _ _ _ => le_rfl
    obtain ⟨x,_,hx,_⟩ := prepare_ok hl ha
    obtain ⟨hr,_,hs⟩ := (Assembly.empty 0 m he full).1 K x
    exact hx.ordered hr (fun h => ⟨(hs h).1,(hs h).2, (hs h).1.first_empty he⟩)
  · obtain ⟨hx,_,_⟩ := separate_ok (a:=a) (g:=none) (b:=0) (fun _ _ _ => le_rfl) ha
    have hv := ((separate n p m).run_same h (height none) a).1
    simp only [Code.run,Run.bind_val,hv]
    obtain ⟨hr,_,hs⟩ := hq ((separate n p m).run (height none) a).val
    exact hx.ordered hr hs

theorem start_peak (a : Buffers n p m ℚ) (ha : Promise 2 a)
    (hq : ∀ x : Data n p m ℚ, (q.run bits x).peak ≤ P.eval (inputLength x)) :
    ((start q).run bits a).peak ≤ (wrap P).eval (length a) := by
  rw [start]
  split
  · simp [Code.run,Run.tab,Run.step,Run.bind,Run.pure]
  · next he =>
    have ht := separate_ok (low a) ha
    rw [height_rational] at ht
    rw [Code.run,Run.bind_peak]
    have hm := peak_bound P ht.2.1
    rw [guard,ite_eq_right he] at hm
    exact (max_le_max ht.2.2 (hq ((separate n p m).run bits a).val)).trans hm

end Rank2.Audit.Dense
