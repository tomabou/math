import FastLDMI.Window.Cache.Right

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open DTree Arms.Dag MM Blocking.Emit Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {κ : ℕ}
  {i j : V} {l : List V} {n k m : ℕ} {q : V → ℤ} {c : ℤ}
  {s t : State V K} {D : Data V K} {M : Model D} {p : Keys V}
  {a b : Option V} {P R : Finset V} {e : Bank V K}
variable {Q : Agenda V} {d : Desk V K} {A B : ℕ}
variable {E : Data V K} {F : Roster V K} {r : V → V} {z : Trace V}
  {f : V → K} {g : V → ℕ} {T : V → Finset V}
variable [DecidableEq K] {C : Clerk V K} {u : Marks V}
variable {y y₁ : Notebook V K}
variable {h : V} {o : Option (Option V)}
variable {w : V → Record V} {keep : V → Bool} {b₀ : Record V}

/-! # Combining summaries from explicitly listed coordinates -/

def collect {A : Type} (g : V → ℕ) (r : Option V → ℕ)
    (f : A → Result (Contact V)) : List A → Result (Contact V)
  | [] => ⟨none,steps [.read,.jump,.write]⟩
  | i::l =>
    let x := f i
    let y := collect g r f l
    ⟨preferred g r r x.value y.value,x.cost+y.cost+steps [
      .read,.jump,.read,.read,.jump,.read,.write,.read,.read,.read,.read,.jump,.read,.write,
      .read,.jump,.read,.jump,.read,.read,.read,.read,.read,.read,.jump,.read,.read,.jump,
      .read,.jump,.read,.read,.jump,.read,.jump,.read,.read,.jump,.read,.jump,.read,.write]⟩

omit [Fintype V] in
theorem collect_ok {A : Type} {r : Option V → ℕ} {f : A → Result (Contact V)}
    {l : List A} {U : A → V × Option V → Prop} {u : A → ℕ}
    (p : Function.Injective g) (v : ∀ i ∈ l, Best g r (U i) (f i).value)
    (a : ∀ i ∈ l, (f i).cost ≤ u i) :
    Best g r (fun x => ∃ i ∈ l,U i x) (collect g r f l).value ∧
    (collect g r f l).cost ≤ 3+42*l.length+(l.map u).sum := by
  induction l with
  | nil => simp [collect,Best,steps]
  | cons i l ih =>
    obtain ⟨x,y⟩ := ih (fun _ h => v _ (List.mem_cons_of_mem _ h))
      (fun _ h => a _ (List.mem_cons_of_mem _ h))
    have m := a _ List.mem_cons_self
    simp only [collect,steps,List.length_nil,List.length_cons,List.sum_cons,List.map_cons]
    refine ⟨(v _ List.mem_cons_self).union x ?_ p,by omega⟩
    intro y
    simp [or_and_right,exists_or]

omit [Fintype V] [DecidableEq V] in
theorem Best.congr {r : Option V → ℕ} {U W : V × Option V → Prop} {a : Contact V}
    (y : Best g r U a) (m : ∀ i, U i ↔ W i) : Best g r W a :=
  (funext fun i => propext (m i) : U = W) ▸ y

theorem finish_interval {x : Contact V} (v : s.Valid M)
    (r : Interval D s g h b₀) (p : Function.Injective g)
    (y : Best g s.rank (rightOf s D (family D.hub h) b₀.cut) x) :
    Gold s.rank s.last (Roster.now s D) (family D.hub h) g
      (preferred g s.rank s.rank b₀.hit x) := by
  refine gold_iff.mpr ((gold_iff.mp r.best).union y ?_ p)
  rintro ⟨i,a⟩
  constructor
  · rintro ⟨m,⟨x,z⟩,e⟩
    rcases le_or_gt (s.rank a) b₀.cut with t|t
    · exact .inl ⟨m,⟨x,t⟩,e⟩
    exact .inr ⟨m,t,e⟩
  rintro (⟨m,⟨x,z⟩,e⟩|⟨m,z,e⟩)
  · exact ⟨m,⟨x,v.book.bound _⟩,e⟩
  exact ⟨m,⟨lt_of_le_of_lt (Nat.zero_le _) z,v.book.bound _⟩,e⟩

end
end FastLDMI.Gliding
