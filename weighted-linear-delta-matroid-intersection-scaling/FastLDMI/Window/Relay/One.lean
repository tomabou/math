import FastLDMI.Window.Relay.Catalog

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

def entry (J : Dates V) (e : Bank V K) (y : V) (n : ℕ) (i : V) :=
  let a := e.cell i y
  (⟨if 0 < J.stamp i ∧ J.stamp i ≤ n ∧ a.value ≠ 0 then some (y,some i) else none,
    a.cost+steps [.read,.read,.jump,.read,.read,.read,.read,.jump,.read,.read,.jump,
      .read,.read,.jump,.read,.read,.read,.jump,.read,.read,.write,.write,.write]⟩ :
    Result (Contact V))

def test (g : V → ℕ) (J : Dates V) (e : Bank V K) (n : ℕ) (i : V) :=
  let k := collect g J.rank (entry J e i n) J.indices
  (⟨k.value,k.cost+steps [.read,.read,.read,.read,.read,.jump,.read,.read,.write]⟩ :
    Result (Contact V))

omit [Fintype V] in
theorem entry_ok (j : V) (n : ℕ) (i : V) (a : e.Serves E κ) :
    Best g J.rank (fun x => x = (j,some i) ∧ Touch J.rank n (Trace.row E j) (some i))
      (entry J e j n i).value ∧ (entry J e j n i).cost ≤ κ+23 := by
  simp only [entry,a.value,steps,List.length_nil,List.length_cons]
  refine ⟨?_,Nat.add_le_add_right (a.cost i j) _⟩
  have h : Touch J.rank n (Trace.row E j) (some i) ↔
      0 < J.stamp i ∧ J.stamp i ≤ n ∧ E.B i j ≠ 0 := by
    simp [Touch,Present,Trace.row,Dates.rank,and_assoc]
  split
  · exact ⟨⟨rfl,h.mpr (by assumption)⟩,by rintro _ ⟨rfl,_⟩; exact ⟨le_rfl,fun _ => le_rfl⟩⟩
  exact fun _ k => (by assumption : ¬(_ ∧ _ ∧ _)) (h.mp k.2)

theorem Right.test_ok (u : Right s g m J) (j : V) (n : ℕ) (a : e.Serves E κ)
    (b : Function.Injective g) :
    Best g J.rank (Extras s J.rank n (Trace.row E) {j}) (test g J e n j).value ∧
    (test g J e n j).cost ≤ 12+(65+κ)*(added s).card := by
  obtain ⟨x,y⟩ := collect_ok (l := J.indices) (u := fun _ => κ+23) b
    (fun i _ => (entry_ok (J := J) (g := g) j n i a).1)
    (fun i _ => (entry_ok (J := J) (g := g) j n i a).2)
  refine ⟨x.congr ?_,?_⟩
  · rintro ⟨i,b⟩
    cases b with
    | none => simp [Extras,extra]
    | some k =>
      simp only [Extras,inZone,u.mem,Prod.mk.injEq,Option.some.injEq,mem_singleton]
      grind
  simp only [test,steps,List.length_nil,List.length_cons]
  rw [List.map_const',List.sum_replicate_nat,u.length,mul_comm _ (κ+23),add_mul] at y
  rw [add_mul]
  omega

end Relay

end
end FastLDMI.Gliding
