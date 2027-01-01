import FastLDMI.Lagoon.Main
import FastLDMI.Arms.TJ.Single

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


structure Input (h q : V → V) (B : Matrix V V K) (A : Site V K) (H δ : Finset V)
    (m : V → V) : Prop extends TJ.Input q B A δ m where
  mirror : Mirror h q A.zone
  apart : Disjoint A.zone H

structure Built (h q : V → V) (B : Matrix V V K) (A : Site V K) (H δ : Finset V)
    (m : V → V) (F : TF.Book V K n) (o : TJ.Extended.Reply V K) (c : ℕ) : Prop extends
    toSite : Input h q B A H δ m, TJ.Extended.Rule q B A δ m F o where
  good : TF.Good o.api (project (erased δ m A.zone) F) c
  unique : TF.Unique o.api

variable {w : Built h q B A H δ m F o c}

namespace Built
include w

theorem won (g : V → K) (s : Finset V) :
    Won h B A g s ↔ TF.Success q B A g s :=
  ⟨fun ⟨a,b⟩ => ⟨⟨a.sub,(w.mirror.sub a.sub).shape.mp a.legal,a.nonempty⟩,b⟩,
   fun ⟨a,b⟩ => ⟨⟨a.sub,(w.mirror.sub a.sub).shape.mpr a.whole,a.nonempty⟩,b⟩⟩

theorem best (l : List V) (a : F.starts g i) : Best H l h B A g (F.pick i) := by
  obtain ⟨u,t⟩ := w.full.first _ _ a
  refine ⟨(w.won _ _).mpr u,fun D m k => t D ?_ ((w.won _ _).mp k)⟩
  exact fun _ e => m.out _ e (disjoint_left.mp w.apart (u.1.sub e))

theorem miss (a : F.silent g) : ¬sees h B A.zone A.normal g :=
  fun y => w.full.miss _ a (w.mirror.test.mp y)

end Built


end
end FastLDMI.Brook
