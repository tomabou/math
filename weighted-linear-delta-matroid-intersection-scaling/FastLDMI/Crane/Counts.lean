import FastLDMI.Crane.Pins

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Crane
open Global.Finder Arms Polar Star
noncomputable section
variable {U K : Type} [Fintype U] [DecidableEq U] [Field K]
    {S : Slots U} {h i j k p : U} {B : Matrix U U K} {f g x : U → K} {q : U → ℤ} {a : ℤ}
    {w : Heavy.Problem S B f h q a} {d e : Finset U} {l : List U}
variable {r : Fin l.length → U} {t : Plan S h l r} {y z : Fin l.length} {u v : Finset (V l)}
variable {M : List (V l)} {c : Crown S h l M} {b : V l}
attribute [local instance 2000] instBEqOfDecidableEq
variable {R : List (V l)} {D : Axis (V l)} {w₀ : Axis U} {n : ℕ}


def Fringe (S : Slots U) (h : U) (l : List U) (R : List (V l)) :=
  R.Nodup ∧ ∀ i, i ∈ R ↔ i ∉ star S h l

theorem total (S : Slots U) (h : U) :
    (fiber S h).card + Heavy.side S h = Fintype.card U + 1 := by
  unfold fiber Heavy.side
  rw [← Nat.add_assoc,card_filter_add_card_filter_not,card_univ]

theorem width (l : List U) (D : Axis (V l)) :
    D.len = Fintype.card U + l.length := by
  rw [D.length_eq,Fintype.card_sum,Fintype.card_fin]

theorem positive_side (S : Slots U) (h : U) : 1 ≤ Heavy.side S h := Nat.succ_pos _

theorem side_le (w₀ : Axis U) (S : Slots U) (h : U) : Heavy.side S h ≤ w₀.len + 1 := by
  rw [w₀.length_eq]
  have := total S h
  omega

theorem roster_bound (o : Roster S h l) : l.length+1 ≤ Heavy.side S h := by
  unfold Heavy.side
  have sub : l.toFinset ⊆ univ.filter (fun i => S.hub i ≠ h) := by
    intro i m
    exact mem_filter.mpr ⟨mem_univ _,((o.mem _).mp (List.mem_toFinset.mp m)).1⟩
  simpa only [List.toFinset_card_of_nodup o.nodup] using Nat.add_le_add_right (card_le_card sub) 1

theorem dimension (o : Roster S h l) (D : Axis (V l)) (w₀ : Axis U) :
    D.len+1 ≤ 2*(w₀.len+1) := by
  have := (roster_bound o).trans (side_le w₀ S h)
  rw [width,w₀.length_eq];rw [w₀.length_eq] at this
  omega

theorem side_bound (o : Roster S h l) (b : Fringe S h l R) :
    R.length+1 ≤ 3 * Heavy.side S h := by
  have m : (star S h l)ᶜ = R.toFinset := by
    ext i;rw [mem_compl,List.mem_toFinset,b.2]
  have p := card_add_card_compl (star S h l)
  rw [m,List.toFinset_card_of_nodup b.1,Fintype.card_sum,Fintype.card_fin] at p
  have := roster_bound o
  have a₀ := total S h
  rw [star] at p
  split at p
  · rw [native,card_image_of_injective _ Sum.inl_injective] at p
    omega
  rw [card_empty] at p;omega

include w c
theorem arm_count (a₀ : 2 < (fiber S h).card) :
    2 ≤ M.length ∧ (inl h :: M).length % 2 = 0 := by
  have z := Crown.length (w:=w) (c:=c)
  constructor
  · omega
  rw [List.length_cons,z]
  exact w.evenHeavy

theorem second (p : U) (a₀ : 2 < (fiber S h).card) :
    ∃ i, inl i ∈ M ∧ i ≠ p := by
  obtain ⟨b,v,s⟩ := exists_mem_ne (s:=M.toFinset)
    (by rw [List.toFinset_card_of_nodup (Crown.nd (c:=c))]; exact (arm_count (w:=w) (c:=c) a₀).1)
    (inl p)
  obtain ⟨i,rfl,g,m⟩ := (c.occ _).mp (List.mem_toFinset.mp v)
  exact ⟨i,List.mem_toFinset.mp v,fun e => s (congrArg inl e)⟩

end
end FastLDMI.Crane
