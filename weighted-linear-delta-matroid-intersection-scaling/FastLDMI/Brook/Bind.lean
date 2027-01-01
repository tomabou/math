import FastLDMI.Brook.Ask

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


def install (U : Type) (d : Axis V) (δ : Finset V) (m : V → V) (A : Site V K)
    (o : TJ.Extended.Reply V K) (n : ℕ) := do
  let y ← Brook.choose d δ m A o n
  let t ← stubs U d o y
  let r ← Pulse.ref ([] : List (Jet.Rod U K))
  Lagoon.pack t r (readOut o y) (search d n o)

namespace Built
include w

theorem install_le (d : Axis V) :
    (install U d δ m A o n).time ≤ 120*(A.zone.card+1)*(d.len+1) := by
  have j := w.full.dim
  have b := choose_le (n:=n) (δ:=δ) (m:=m) (A:=A) (o:=o) (d:=d)
  have r := stubs_le (U:=U) (d:=d) (o:=o) (L:=series n δ m A o)
  have v := w.count
  simp only [install,Pulse.bind_time,Pulse.bind_val,Pulse.ref_time,Lagoon.pack,Pulse.join,
    choose_val,←j]
  ring_nf at b ⊢;omega

include e₀ y₀ b₀ a₀

theorem carries (d : Axis V) (S : Slots U) (k₀ p₀ : U) (l : List V) :
    Carries (Lagoon.frame S price k₀ p₀ ι π δ m h B H l) A (ledger ι δ m A F o) (install U d δ m A o n).val
      (rate c) (d.len+1) (A.zone.card+1) (A.zone.card+1) := by
  simp only [install,Pulse.bind_val,Pulse.ref_val,Lagoon.pack,choose_val]
  refine ⟨correct (w:=w) (e₀:=e₀) (y₀:=y₀) (b₀:=b₀) (a₀:=a₀) _ _ _ _,?_,rfl,
    w.matched d ι _,w.quick (e₀:=e₀),fun _ => w.search_ok _⟩
  rw [special_eq,ledger,List.length_map]
  have := w.count
  have := w.full.dim
  unfold rate;ring_nf;omega
end Built


end
end FastLDMI.Brook
