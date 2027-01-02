import NR53.AlarmMap

/-! The signed query is the transposed form on the original axes. Its zero test agrees also in characteristic two. The source has the orientation used by the one-sided gate. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Alarm
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k p i j r s t w c l d : ℕ}
variable {h : ℕ} {b b' : Bool}
variable {u : Plan} {z : Banks} {P : Clocks} {K : Keys} {x y : Addr}
variable {D D' : ℤ} {r₀ : Addr → Bool}
variable {f : Result} {a₀ : Record} {L : Keys}
open NR53.Front
variable {a : Drive F}
variable {e : Front.Data F} {y₀ : MapData F} {B : Grid F}
open Skew Skew.Hubs
variable {U H : Type} [Fintype U] {M : Family F (Fin n) U} {R : Hubs M H}

theorem routeOf_agrees (w : OnRoot R a) (e : shape u a) (b : Between a B) :
    Agrees u a (routed (routeOf a) (Held.signed (rows u) B)) := by
  intro j h i l
  rw [routeOf_value e (w.data.bound.trans_eq w.data.length.symm) b h l,frontTable]
  by_cases v : j = a.1.1.1.2
  · simp [v]
  rw [ite_eq_right v,ite_eq_right v,turned]
  by_cases y : markAt (rootMap a) j = markAt (rootMap a) i
  · simp [y]
  rw [ite_eq_right y,ite_eq_right (Ne.symm y)]
  have s : j < a.1.1.1.2 := by rw [e.1] at h; omega
  have k : j < n := s.trans_le w.data.bound
  have t : i < n := l.trans_eq (e.2.trans w.data.length)
  classical
  let : Fintype H := Fintype.ofSurjective R.ofAxis (fun k => ⟨_,R.own k⟩)
  obtain ⟨A,d,c⟩ := w.guide
  have g : bend a.1.1 (rootMap a) j i = -bend a.1.1 (rootMap a) i j := by
    rw [c.pulled w.data.mat ⟨j,k⟩ ⟨i,t⟩,c.pulled w.data.mat ⟨i,t⟩ ⟨j,k⟩]
    exact M.form.skew _ _
  rw [g,neg_eq_zero]

theorem routeOf_valid (w : OnRoot R a) (e : shape u a) (b : Between a B) :
    WithinBoard u (routeOf a) (n+1) ∧
    Agrees u a (routed (routeOf a) (Held.signed (rows u) B)) :=
  ⟨by rw [← w.data.length]; exact routeOf_ok e (w.data.bound.trans_eq w.data.length.symm),routeOf_agrees w e b⟩

end NR53.Alarm
