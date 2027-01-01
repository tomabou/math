import FastLDMI.Arms.Route.Chosen

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Arms.Route
open TF Coordinates Polar Dag

variable {T I K : Type} [DecidableEq T] [DecidableEq I]
    [Fintype T] [Fintype I] [Field K]
    {B : Mat (Axes T I) K} {l r : T} {live t : Finset T}
    {a b : Finset I} {s u : Finset (I ⊕ I)}

open Blocking MM
noncomputable section

variable {tt : Axis T} {ii : Axis I} {Z : List (Pair I)}
    {n m k b' : ℕ} {D : Splitter (Pair I) K}

/-! # Finding one feasible initial terminal pair, or certifying exhaustion -/

variable [DecidableEq K]

def win (tt : Axis T) (ii : Axis I) (B : Mat (Axes T I) K) (live : Finset T) :
    Measured (Option (HI.Victory T I)) :=
  let z := HI.Code.standard tt ii
  let y := Fixed.materialize tt ii B live
  ⟨(z.shortest y.value).map Prod.fst,
    y.cost+HI.Code.time z K y.value+steps [.read,.read,.jump,.read,.jump,.read,.read,
      .read,.jump,.read,.jump,.read,.read,.write]⟩

def Found (B : Mat (Axes T I) K) (live : Finset T) : Option (HI.Victory T I) → Prop
  | none => ∀ t ⊆ live, ∀ a, Reg B (axes t a) → t = ∅
  | some v => v.terminals ⊆ live ∧ Reg B (axes v.terminals v.pairs) ∧ v.terminals.card = 2

theorem found (tt : Axis T) (ii : Axis I) (e : Alt B) (live : Finset T) :
    Found B live (win tt ii B live).result := by
  let z := HI.Code.standard tt ii
  have p := z.certified HI.Code.enough (Fixed.prune_alt (live := live) e)
  simp only [win,Fixed.materialize_spec.1]
  change Found B live ((z.shortest (Fixed.prune B live)).map Prod.fst)
  cases t : z.shortest (Fixed.prune B live) with
  | none =>
    rw [t] at p
    exact fun _ m _ k => Fixed.miss_empty e (Fixed.ground_stop p) m k
  | some w =>
    obtain ⟨q,r⟩ := w
    rw [t] at p
    obtain ⟨a,_⟩ := p
    have y := Fixed.ground_shortest a
    obtain ⟨m,u⟩ := (HI.plain_tight _ _).mp y.chosen
    exact ⟨m,u,by simpa using y.terms⟩

theorem win_time (tt : Axis T) (ii : Axis I) (e : Alt B) (live : Finset T) :
    (win tt ii B live).time ≤ 324000100*(Fixed.width T I)^2 := by
  let z := HI.Code.standard tt ii
  have q := HI.Code.bound z K HI.Code.enough _ (Fixed.prune_alt (live := live) e)
  have y := Nat.pow_le_pow_left (HI.Code.size_standard (T := T) (I := I)) 2
  have m := q.trans (Nat.mul_le_mul_left 36000000 y)
  have r : (Fixed.materialize tt ii B live).cost ≤ 27*(Fixed.width T I)^2 :=
    Fixed.materialize_spec.2
  simp only [win,Fixed.materialize_spec.1,steps,List.length_cons,List.length_nil]
  change (Fixed.materialize tt ii B live).cost + HI.Code.time z K (Fixed.prune B live) + 14 ≤ _
  unfold Fixed.width at r ⊢
  ring_nf at m r ⊢
  omega

def blank (tt : Axis T) := Cells.mask tt (fun _ => Cells.off)

theorem blank_spec (tt : Axis T) :
    (blank tt).value = ∅ ∧ (blank tt).cost ≤ 8+8*Fintype.card T := by
  obtain ⟨k,w⟩ := Cells.mask_spec tt (fun _ => Cells.off) (k := 1) (fun _ => le_rfl)
  rw [tt.length_eq] at w
  exact ⟨by ext i; rw [blank,k]; simp [Cells.off],w⟩

end
end FastLDMI.Arms.Route
