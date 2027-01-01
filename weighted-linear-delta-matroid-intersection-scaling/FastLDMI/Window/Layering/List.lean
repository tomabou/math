import FastLDMI.Window.Layering.Label

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Tier Tier.Sectional Conform Foil Spool Stride
noncomputable section
namespace Layering
open Canopy MM
open Arms.Dag (steps)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j h k r : V} {C H J D E : Finset V} {m σ : V → V} {owner : V → Option V} {q : V → ℤ}
  {l t : ℤ} {f g : V → K} {P : Book V K} {Y : Tier.Bin V K}
  {A B X Z : Matrix V V K} {M N L : Polar.Change V K}
  {x y z w o : Store V K} {v : Axis V} {n b e d : ℕ}
  {R T : V → Prop} {c : V → Twig V K} {p : Twig V K}
  {d₀ d₁ : Board V K} {order order' refs roots : List V}
def forked : Twig V K → Bool
  | .fork .. => true
  | _ => false

theorem eligible : ¬ Guarded Y R h p ↔ forked p = true ∧ ¬ Tier.Pinned Y R h := by
  cases p with
  | point | pair => simp [Guarded,forked]
  | fork l f a c =>
    have e : Guarded Y R h (.fork l f a c) ↔ Tier.Pinned Y R h :=
      ⟨fun p => p _ _ _ _ rfl,fun p _ _ _ _ _ => p⟩
    rw [e]; simp [forked]

def test (p : Plate V K) (E : Finset V) (a : V → ℕ) (h : V) :=
  (⟨decide (p.m h = h ∧ h ∈ E ∧ forked (p.nodes h) ∧ 0 < a h),
    steps [.read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.jump,.jump,.jump,.jump,.jump,.write]⟩ : Result Bool)

def schedule (v : Axis V) (owner : V → Option V) (p : Plate V K) (E : Finset V) :=
  let a := outsiders v owner p.m
  let q := Crown.count v p.m a.value
  let y := Session.Add.choose (test p E q.value) v.indices
  (⟨y.value,a.cost+q.cost+y.cost+steps [.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,.read,.read,.write]⟩ :
    Result (List V))

theorem schedule_ok (v : Axis V) (Y : Tier.Bin V K) (x : Store V K) (E : Finset V) :
    let q := schedule v Y.owner (plate x) E
    (∀ h, h ∈ q.value ↔ Ample Y (· ∈ E) x h) ∧ q.value.Nodup ∧ q.cost ≤ 100*(v.len+1) := by
  let a := outsiders v Y.owner x.m
  let q := Crown.count v x.m a.value
  obtain ⟨e,b⟩ := Session.Add.chosen (test (plate x) E q.value) v.indices (n:=22)
    (fun _ => le_rfl)
  have j := (outsiders_ok v Y.owner x.m).2
  have u := Crown.count_time v x.m a.value
  have c : a.value.length ≤ v.len := by
    rw [show a.value = _ from (outsiders_ok v Y.owner x.m).1]
    obtain ⟨_,_,w,-⟩ := Crown.kept_ok v (misses Y.owner x.m)
    rw [w,v.length_eq]; exact card_le_univ _
  change (∀ h, h ∈ (Session.Add.choose (test (plate x) E q.value) v.indices).value ↔ _) ∧
    (Session.Add.choose (test (plate x) E q.value) v.indices).value.Nodup ∧
    a.cost+q.cost+(Session.Add.choose (test (plate x) E q.value) v.indices).cost+20 ≤ _
  rw [e]
  refine ⟨?_,v.nodup.filter _,?_⟩
  · intro h; rw [List.mem_filter]
    by_cases t : x.m h = h
    · have w : 0 < q.value h ↔ _ := missed v _ Y t
      simp only [test,plate,decide_eq_true_eq,Ample,v.contains,t,true_and,eligible,w]
    simp [test,plate,Ample,t]
  change a.cost ≤ _ at j
  change q.cost ≤ _ at u
  change _ ≤ 3+31*v.len at b
  omega

end Layering

end
end FastLDMI.Gliding
