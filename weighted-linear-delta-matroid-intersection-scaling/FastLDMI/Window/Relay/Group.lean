import FastLDMI.Window.Relay.Elect

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open DTree Arms.Dag MM Blocking.Emit Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {κ : ℕ}
  {i j : V} {l : List V} {n k m : ℕ} {q : V → ℤ} {c : ℤ}
  {s t : State V K} {D : Data V K} {M : Model D} {p : Keys V}
  {a : Option V} {P R : Finset V} {e : Bank V K}
variable {Q : Agenda V} {d : Desk V K} {A B : ℕ}
variable {E : Data V K} {F : Roster V K} {r : V → V} {z : Trace V}
  {f : V → K} {g : V → ℕ} {T : V → Finset V}
variable [DecidableEq K] {C : Clerk V K} {u : Marks V}
variable {y y₁ : Notebook V K}
variable {h : V} {o : Option (Option V)}
variable {w : V → Record V} {keep : V → Bool} {b₀ : Record V}

namespace Relay
variable {b : V → Bool} {v : Index V} {r₀ : Option V → ℕ}
variable {J : Dates V} {e₁ : Bank V K}

/-! # Repeating inserted-column probes over the arms of one pin -/

def arm (g : V → ℕ) (J : Dates V) (e : Bank V K) (h : V) (n : ℕ) (i : V) :=
  if i = h then (⟨none,steps [.read,.read,.jump,.write]⟩ : Result (Contact V)) else
    let k := test g J e n i
    ⟨k.value,k.cost+steps [.read,.read,.jump,.read,.read,.read,.read,.jump,.read,.write]⟩

def examine (g : V → ℕ) (J : Dates V) (e : Bank V K) (h : V) (n : ℕ) (l : List V) :=
  collect g J.rank (arm g J e h n) l

theorem Right.arm_ok (u : Right s g m J) (h i : V) (n : ℕ) (a : e.Serves E κ)
    (b : Function.Injective g) :
    Best g J.rank (Extras s J.rank n (Trace.row E) (({i} : Finset V).erase h))
      (arm g J e h n i).value ∧
    (arm g J e h n i).cost ≤ 22+(65+κ)*(added s).card := by
  by_cases x : i = h
  · subst i
    simp only [arm,if_true,steps,List.length_nil,List.length_cons]
    refine ⟨?_,by omega⟩
    intro y k
    simpa using k.1.1
  obtain ⟨y,z⟩ := u.test_ok i n a b
  simp only [arm,if_neg x,erase_eq_of_notMem (show h ∉ ({i} : Finset V) from
    by simp [Ne.symm x]),steps,List.length_cons,List.length_nil]
  exact ⟨y,by omega⟩

theorem Right.examine_ok (u : Right s g m J) (h : V) (n : ℕ) (a : e.Serves E κ)
    (b : Function.Injective g) (l : List V) :
    Best g J.rank (Extras s J.rank n (Trace.row E) (l.toFinset.erase h))
      (examine g J e h n l).value ∧
    (examine g J e h n l).cost ≤ 3+(64+(65+κ)*(added s).card)*l.length := by
  obtain ⟨x,y⟩ := collect_ok (l := l) (u := fun _ => 22+(65+κ)*(added s).card)
    b (fun i _ => (u.arm_ok h i n a b).1) (fun i _ => (u.arm_ok h i n a b).2)
  refine ⟨x.congr ?_,?_⟩
  · rintro ⟨i,j⟩
    simp only [Extras,inZone,mem_erase,List.mem_toFinset,mem_singleton]
    grind
  rw [List.map_const',List.sum_replicate_nat,mul_comm l.length,add_mul] at y
  rw [examine,add_mul]
  omega

end Relay

end
end FastLDMI.Gliding
