import FastLDMI.Brook.Fetch

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Brook
open Arms Polar Gale Coast Arms.TJ Shoal Crag Reef
open Global.Finder
noncomputable section

variable {U V K : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] [Field K]
    {h q m : V → V} {B : Matrix V V K} {s t H δ : Finset V} {Q : V → ℤ}
    {f g x y : V → K} {A : Site V K} {p u : V} {l : List V}
    {d : Axis V} {n c k j : ℕ} {i i' : Fin n} {P R L : List (Fin n)}
    {F : TF.Book V K n} {o : TJ.Extended.Reply V K}
    {ι : U → V} {π : V → U} {price : U → ℤ} {S : Slots U}
    {k₀ p₀ i₀ : U} {x₀ : U → K}
    {e₀ : Fen.Frame δ ι π} {y₀ : ∀ i, Q (ι i) = price i}
    {b₀ : Colors B univ Q} {a₀ : Mono A.zone Q A.normal}

variable {w : Built h q B A H δ m F o c}

variable [DecidableEq K]


def values (n : ℕ) (o : TJ.Extended.Reply V K) (g : V → K) := do
  let t ← Pulse.ref o.api
  let e ← Pulse.ref t.eval
  let l ← Quay.pay (e g)
  Quay.expose n 0 l

def readOut (o : TJ.Extended.Reply V K) (I : List (Fin n)) (g : V → K) := do
  let r ← values n o g
  let z ← Crag.listed I (Pulse.read r)
  -- The light case has no rods. The unaddressed source view is empty.
  Pulse.join z (0 : ℕ → K)

namespace Built
include w

theorem count : (series n δ m A o).length ≤ n :=
  (List.length_filter_le _ _).trans List.length_finRange.le

theorem values_eq (b : blank (erased δ m A.zone) g) :
    (values n o g).val = fun i => g ⬝ᵥ F.arm i := by
  simp only [values,Pulse.bind_val,Pulse.ref_val,Quay.pay_val,w.good.run,Shield.project_dot,
    Shield.drop_eq b,(Quay.expose_ok _ _).1]

theorem values_le (g : V → K) :
    (values n o g).time ≤ (c+40)*(n+1) := by
  simp only [values,Pulse.bind_time,Pulse.ref_time,Pulse.bind_val,Pulse.ref_val,Quay.pay_time,
    Quay.pay_val,w.good.run]
  have h := w.good.time g
  have z := (Quay.expose_ok (0:K) (fun i => g ⬝ᵥ (project (erased δ m A.zone) F).arm i)).2
  ring_nf at h ⊢;omega

include e₀

theorem quick (x₀ : U → K) :
    (readOut o (series n δ m A o) (Fen.fill δ π x₀)).Ensures
      (fun z => z.1 = (special (ledger ι δ m A F o).entries).map (act x₀) ∧
        ∀ w ∈ (ledger ι δ m A F o).rods, z.2 w.key = (ledger ι δ m A F o).cash x₀ w.key)
      (rate c*(A.zone.card+1)) := by
  have z := w.values_eq (g:=Fen.fill δ π x₀) (fun _ v => Fen.clean _ _ _ _ (mem_filter.mp v).2.1)
  simp only [Pulse.Ensures,readOut,Pulse.bind_val,Pulse.bind_time,Pulse.join,z,special_eq]
  refine ⟨⟨?_,by simp [ledger]⟩,?_⟩
  · simp only [Crag.listed_val,Pulse.read,ledger,List.map_map,Function.comp_def,response (e₀:=e₀)]
  have y := Crag.listed_le (l:=series n δ m A o)
    (v:=Pulse.read (fun i => Fen.fill δ π x₀ ⬝ᵥ F.arm i)) (b:=3) (fun _ => le_rfl)
  have d := w.count
  have u := w.full.dim
  have v := w.values_le (Fen.fill δ π x₀)
  unfold rate;rw [← u];ring_nf at v ⊢;omega

end Built


end
end FastLDMI.Brook
