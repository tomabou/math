import FastLDMI.Brook.Rows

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


include w e₀ y₀ b₀ a₀

theorem correct (S : Slots U) (k₀ p₀ : U) (l : List V) :
    Correct (Lagoon.frame S price k₀ p₀ ι π δ m h B H l) A (ledger ι δ m A F o) := by
  refine ⟨useful (w:=w) (e₀:=e₀),?_,?_,fun _ => miss (w:=w) (e₀:=e₀),fun _ _ => best (w:=w) (e₀:=e₀) _,?_,?_,?_,?_,?_,?_,
    fun _ _ _ => no_line _ _,fun _ => ⟨rfl,rfl⟩⟩
  · intro e y i t
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp y
    exact by_contra fun u => t ((w.full.inside j).1 _ u)
  · intro e y
    obtain ⟨j,x,rfl⟩ := List.mem_map.mp y
    have b : Colors B A.zone Q := fun i _ j _ => b₀ i (mem_univ _) j (mem_univ _)
    have k : Basin.Scoped A.zone Q (F.arm j) :=
      ⟨(w.full.inside j).1,w.homogeneous Q b a₀ j⟩
    obtain ⟨t,u⟩ := Fen.color k
    exact ⟨t,fun i v => (y₀ i).symm.trans (u _ v),fun _ m => nomatch m⟩
  · exact fun _ v => (absent _ v).elim
  · exact fun _ _ _ h _ d => (absent _ (occurs.mk h d)).elim
  · exact fun _ _ _ h _ d => (absent _ (occurs.mk h d)).elim
  · intro e n i d
    rw [unnamed n] at d
    contradiction
  · exact fun _ v => (absent _ v).elim
  exact fun _ v => (absent _ v).elim


end
end FastLDMI.Brook
