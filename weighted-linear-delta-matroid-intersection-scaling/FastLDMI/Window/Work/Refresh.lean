import FastLDMI.Window.Work.Wake

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open DTree Arms.Dag MM Blocking.Emit Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {κ : ℕ}
  {i j h : V} {l w : List V} {n k : ℕ} {q : V → ℤ} {c : ℤ}
  {s t : State V K} {D : Data V K} {M : Model D} {p : Keys V}
  {a b : Option V} {P R : Finset V} {e : Bank V K}

namespace Desk
variable {d : Desk V K} {g : V → Option (Option V)} {m : V → V}

variable {A : Type} {f : V → A → Result A}

def patch (f : V → A → Result A) : List V → (V → A) → Result (V → A)
  | [],g => ⟨g,steps [.read,.jump,.read,.write]⟩
  | i::l,g =>
    let x := f i (g i)
    let r := patch f l (Function.update g i x.value)
    ⟨r.value,x.cost+r.cost+steps [.read,.jump,.read,.read,.read,.read,.read,.jump,
      .read,.read,.read,.write,.read,.read,.read,.jump,.read,.write]⟩

omit [Fintype V] in
theorem patch_value (v : ∀ i x, (f i (f i x).value).value = (f i x).value)
    (l : List V) (g : V → A) (j : V) :
    (patch f l g).value j = if j ∈ l then (f j (g j)).value else g j := by
  induction l generalizing g with
  | nil => simp [patch]
  | cons i l ih =>
    rw [patch,ih]
    by_cases z : j = i
    · subst j
      simp [v]
    simp [Function.update_of_ne z,z]

omit [Fintype V] in
theorem patch_cost (v : ∀ i x, (f i x).cost ≤ κ) (l : List V) (g : V → A) :
    (patch f l g).cost ≤ (18+κ)*l.length+4 := by
  induction l generalizing g with
  | nil => simp [patch,steps]
  | cons i l ih =>
    have a := ih (Function.update g i (f i (g i)).value)
    have b := v i (g i)
    simp only [patch,List.length_cons,List.length_nil,steps]
    rw [mul_add,mul_one]
    omega

def alert [DecidableEq K] (e : Bank V K) (i h : V) (a : K)
    (j : V) (x : Option (Option V)) :=
  let u := e.cell j i
  let v := e.cell j h
  (⟨if x.isSome then x else if u.value-a*v.value ≠ 0 then some (some i) else none,
    u.cost+v.cost+steps [.read,.read,.read,.jump,.read,.read,.read,.jump,.read,.jump,.read,.jump,
      .read,.read,.read,.mul,.add,.read,.jump,.read,.jump,.write,.write]⟩ :
       Result (Option (Option V)))

theorem Cache.refresh [DecidableEq K] (a : Cache g s R) (u : s.Valid M) (o : e.Serves D κ)
    (x : s.waits D i) (r : l.toFinset = R) :
    Cache (patch (alert e i (s.tag i) (s.ratio D i)) l g).value (s.commit D i) R ∧
    (patch (alert e i (s.tag i) (s.ratio D i)) l g).cost ≤ (41+2*κ)*l.length+4 := by
  let f := alert e i (s.tag i) (s.ratio D i)
  have z (j b) : (f j (f j b).value).value = (f j b).value := by
    cases b <;> simp only [f,alert,Option.isSome_none,Option.isSome_some,Bool.false_eq_true,
      if_false,if_true]
    split <;> rfl
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro j m h
    have n : j ∈ l := List.mem_toFinset.mp (r.symm ▸ m)
    rw [patch_value z,if_pos n,a.sleep j m h]
    change (f j _).value = _
    have k : (D.B *ᵥ s.trial D i) j =
        D.B j i - s.ratio D i * D.B j (s.tag i) := State.trial_dot ..
    cases b : s.seen j <;>
      simp [f,alert,o.value,record,b,State.commit,k] <;> split <;> simp_all
  · intro j h
    change (patch f l g).value (s.tag j) = _
    rw [patch_value z,a.active j h,u.same_parent x h]
    split <;> rfl
  change (patch f l g).cost ≤ _
  suffices v : ∀ j b, (f j b).cost ≤ 23+2*κ by
    have t := patch_cost v l g
    rwa [← add_assoc] at t
  intro j b
  have m := o.cost j i
  have n := o.cost j (s.tag i)
  simp only [f,alert,steps,List.length_cons,List.length_nil]
  omega

end Desk

end
end FastLDMI.Gliding
