import FastLDMI.Ibis.Publish

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Ibis
open Global.Finder Arms Polar Reef Crag
noncomputable section
variable {U V K : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V] [Field K]
    {S : Slots U} {h i j k p : U} {B : Matrix U U K} {f g x y : U → K} {q : U → ℤ} {a : ℤ}
    {w : Heavy.Problem S B f h q a} {d t : Finset U}
    {L : Ledger U V K} {e z : Ink U V K} {P R Z : List (Ink U V K)}
    {pick : Ink U V K → Finset U}
variable {g₀ : Rules S B f q h k p L pick} [DecidableEq K]
variable {J A : List U} {tag : Ink U V K → U}
variable {b : Labels k Z J tag} {τ : Labels k L.entries J tag}
variable {ρ : U → ℤ} {m : Heavy.Machine U K} {γ : ℕ}
variable {τ₀ : Labels k L.entries m.special tag}
    {u : Published k p h S f q a L tag pick m γ}


include g₀ τ

theorem size (w' : Heavy.Problem S B f h q a) (v : f p ≠ 0) :
    L.rods.length ≤ Heavy.side S h :=
  Jet.Line.sources w' (Rules.guide (τ:=τ) (g₀:=g₀) v) (Rules.rods (τ:=τ) (g₀:=g₀))

theorem dependent (d : ∀ i ∈ J, y i = x i) (v : i ∈ J) :
    Heavy.baseRow k p (record k L.entries tag pick) f y i =
      Heavy.baseRow k p (record k L.entries tag pick) f x i := by
  by_cases z : i = k
  · simp [Heavy.baseRow,z,d p (Rules.pivot (τ:=τ) (g₀:=g₀))]
  obtain ⟨e,j,rfl⟩ := Labels.row (b:=τ) z
  rw [Heavy.baseRow,Heavy.baseRow,if_neg z,if_neg z,Labels.vec (b:=τ) j,
    dotProduct_comm e.vec y,dotProduct_comm e.vec x]
  exact Rules.same (τ:=τ) (g₀:=g₀) ((guest (τ:=τ) j).mp v) d

omit g₀ in
theorem Values.row {v : Heavy.Signal U K} (a : Values k p f L tag x v) (b : i ∈ J) :
    v.1 i = Heavy.baseRow k p (record k L.entries tag pick) f x i := by
  by_cases z : i = k
  · rw [Heavy.baseRow,if_pos z,z,a.pivot]
  obtain ⟨e,j,rfl⟩ := Labels.row (b:=τ) z
  rw [Heavy.baseRow,if_neg z,Labels.vec (b:=τ) j,dotProduct_comm]
  exact a.extra _ ((guest (τ:=τ) j).mp b)

omit τ
include w u τ₀

theorem core (v : f p ≠ 0) :
    Heavy.Core k p S f h (record k L.entries tag pick) m L.cash γ := by
  refine ⟨Rules.pivot (τ:=τ₀) (g₀:=g₀),v,τ₀.blank,Rules.hub (τ:=τ₀) (g₀:=g₀),
    ?_,u.width,?_,?_,?_,?_⟩
  · intro i y
    by_contra z
    exact y (g₀.named i ((τ₀.outside _).mp z)).1
  · rw [u.bands,Jet.publish_length]
    refine (size (τ:=τ₀) (g₀:=g₀) w v).trans (Nat.le_mul_of_pos_left _ ?_)
    have := u.wide;omega
  · intro x
    refine (u.up x).post ?_
    intro z b
    refine ⟨fun _ y => b.row (τ:=τ₀) y,?_⟩
    rw [u.bands]
    intro w' m'
    obtain ⟨P,a',R,eq,rfl⟩ := Jet.place m'
    rw [(Jet.item_fields _ _ _ _ _ _).2.1]
    exact b.source _ (by rw [eq];simp)
  · intro x y d
    exact ⟨fun _ z => dependent (g₀:=g₀) (τ:=τ₀) d z,
      fun _ _ => congrFun (Rules.cash (τ:=τ₀) (g₀:=g₀) d) _⟩
  intro i n x
  obtain ⟨e,m',p',rfl⟩ := Labels.ordinary (b:=τ₀) n
  rw [Labels.vec (b:=τ₀) m',dotProduct_comm,Jet.offset_eq u.bands]
  exact g₀.ordinary _ m' _ p' _

theorem issued (v : f p ≠ 0) :
    ∃ z, Heavy.Issued k S B f h q a z m γ ∧ Heavy.Flow k S B f h q a z m := by
  have g := Rules.guide (τ:=τ₀) (g₀:=g₀) v
  have r := Rules.rods (τ:=τ₀) (g₀:=g₀)
  have j : m.height = (record k L.entries tag pick).height := u.height
  refine ⟨_,⟨exact_rows (τ:=τ₀) (g₀:=g₀) (w:=w) u.rate,
    Jet.Line.intervals (e:=r) (g₀:=u.bands) (j':=j) (r':=g) u.wide u.rate.outside,
    j,?_,⟨p,L.cash,core (τ₀:=τ₀) (u:=u) (w:=w) (g₀:=g₀) v⟩⟩,
    Jet.Line.flow (w:=w) (e:=r) (g₀:=u.bands) (j':=j) (r':=g) k⟩
  intro i n
  obtain ⟨e,m,rfl⟩ := Labels.row (b:=τ₀) n
  rw [Labels.chosen (b:=τ₀) m]
  exact u.lookup _ m

end
end FastLDMI.Ibis
