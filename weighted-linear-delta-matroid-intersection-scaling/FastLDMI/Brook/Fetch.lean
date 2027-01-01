import FastLDMI.Brook.Select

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


def graph (o : TJ.Extended.Reply V K) : Scaling.Task ℕ (List V) :=
  fun i l t => TF.Unique o.api ∧ o.api.fetch i l t

theorem det (o : TJ.Extended.Reply V K) : (graph o).Deterministic :=
  fun ⟨d,x⟩ ⟨_,y⟩ => d x y

def support (d : Axis V) (o : TJ.Extended.Reply V K) (i : Fin n) : Pull V := fun _ => do
  let _ ← Pulse.ref o.api
  let _ ← Pulse.ref o.api.fetch
  let t ← Pulse.call (graph o) (det o) i.val []
  Cove.lists d t

def stubs (U : Type) (d : Axis V) (o : TJ.Extended.Reply V K) (L : List (Fin n)) :=
  Crag.listed L fun i => do
    let u ← Pulse.ref (support d o i)
    Pulse.join (none : Option U) u

theorem stubs_le : (stubs U d o L).time ≤ 3+L.length*17 :=
  Crag.listed_le (b:=6) (fun _ => by simp only [Pulse.bind_time,Pulse.ref_time,Pulse.join]; decide)

def rate (c : ℕ) := c+500

namespace Built
include w

theorem dim (d : Axis V) : n+1 = A.zone.card ∧ A.zone.card ≤ d.len :=
  ⟨w.full.dim,by rw [Axis.length_eq];exact card_le_univ _⟩

theorem pull (d : Axis V) (i : Fin n) :
    (support d o i ()).Ensures (· = F.pick i) (rate c*(A.zone.card+1)*(d.len+1)) := by
  obtain ⟨s,t,p⟩ := w.good.exists_fetch i
  obtain ⟨a,b,y⟩ := w.good.fetch_spec _ _ _ p
  obtain ⟨x,z⟩ := Pulse.call_run (p:=graph o) (x:=i.val) (y:=s) (n:=t)
    (det _) [] ⟨w.unique,p⟩
  obtain ⟨g,l⟩ := Cove.lists_ok d s
  simp only [Pulse.Ensures,support,Pulse.bind_time,Pulse.ref_time,Pulse.bind_val,x,z,g]
  refine ⟨b,?_⟩
  have j := w.dim d
  have := Cove.nodup_bound d a
  have v : c*(n+1)^2 ≤ c*(A.zone.card+1)*(d.len+1) := by
    rw [sq,←mul_assoc];gcongr <;> omega
  unfold rate;ring_nf at v y ⊢;omega

theorem matched (d : Axis V) (ι : U → V) (L : List (Fin n)) :
    List.Forall₂ (Crag.Match (rate c*(A.zone.card+1)*(d.len+1)))
      (L.map (ink ι F)) (stubs U d o L).val := by
  rw [stubs,Crag.listed_val]
  induction L with
  | nil => exact .nil
  | cons i L ih => exact .cons ⟨rfl,w.pull _ _⟩ ih

end Built


end
end FastLDMI.Brook
