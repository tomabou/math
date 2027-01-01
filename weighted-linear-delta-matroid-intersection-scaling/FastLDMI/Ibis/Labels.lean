import FastLDMI.Ibis.Receive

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


/-- The tag is used only in the specification of the row table. The
algorithm stores the sequence of scalar labels in the same order as
the delayed supports. -/
structure Labels (k : U) (Z : List (Ink U V K)) (J : List U) (tag : Ink U V K → U) : Prop where
  nd : (Z.map tag).Nodup
  full : ∀ i, i ∈ Z.map tag ↔ i ≠ k
  preserve : ∀ e ∈ Z, ∀ i, e.name = some i → tag e = i
  outside : ∀ i, i ∉ J ↔ occurs Z i
  short : J.Nodup
  blank : k ∈ J

def height (A : List U) (i : U) := A.length - A.idxOf i

def entry (Z : List (Ink U V K)) (tag : Ink U V K → U) (i : U) :=
  Z.getD ((Z.map tag).idxOf i) ⟨none,0,∅⟩

def record (k : U) (Z : List (Ink U V K)) (tag : Ink U V K → U)
    (pick : Ink U V K → Finset U) : Record U K :=
  ⟨univ.erase k,height (Z.map tag),Matrix.of fun i => (entry Z tag i).vec,
    fun i => pick (entry Z tag i)⟩

@[simp] theorem live : i ∈ (record k Z tag pick).indices ↔ i ≠ k := by simp [record]

theorem height_pos (m : i ∈ A) : 0 < height A i :=
  Nat.sub_pos_of_lt (List.idxOf_lt_length_iff.mpr m)

theorem after (m : i ∈ A) (n : j ∈ A) :
    height A i < height A j ↔ A.idxOf j < A.idxOf i := by
  have g := List.idxOf_lt_length_iff.mpr m
  have y := List.idxOf_lt_length_iff.mpr n
  unfold height;omega

theorem levels (m : A.Nodup) (n : ℕ) (z : 0 < n) (e : n ≤ A.length) :
    ∃ i ∈ A, height A i = n := by
  let t : Fin A.length := ⟨A.length-n,by omega⟩
  refine ⟨A.get t,A.get_mem _,?_⟩
  rw [height,List.get_idxOf m]
  dsimp [t];omega

theorem different (m : i ∈ A) (n : j ∈ A) (e : height A i = height A j) : i = j := by
  have g := List.idxOf_lt_length_iff.mpr m
  have y := List.idxOf_lt_length_iff.mpr n
  unfold height at e
  exact (List.idxOf_inj m).mp (by omega)

variable {b : Labels k Z J tag}
namespace Labels
include b

theorem available (m : e ∈ Z) : tag e ≠ k :=
  (b.full _).mp (List.mem_map_of_mem m)

theorem row (h : i ≠ k) : ∃ e ∈ Z, tag e = i :=
  List.mem_map.mp ((b.full i).mpr h)

theorem name (u : Z = P ++ e :: R) :
    tag e ∉ P.map tag ∧ (Z.map tag).idxOf (tag e) = P.length := by
  have m := b.nd
  rw [u,List.map_append,List.map_cons] at m ⊢
  have n := (List.nodup_append.mp m).2.2
  have a : tag e ∉ P.map tag := fun t => n _ t _ List.mem_cons_self rfl
  exact ⟨a,by rw [List.idxOf_append_of_notMem a,List.idxOf_cons_self,List.length_map,Nat.add_zero]⟩

theorem select (m : e ∈ Z) : entry Z tag (tag e) = e := by
  obtain ⟨P,R,u⟩ := List.mem_iff_append.mp m
  rw [entry,(name (b:=b) u).2,u,List.getD_eq_getElem?_getD,List.getElem?_append_right le_rfl]
  simp

theorem vec (m : e ∈ Z) : (record k Z tag pick).vector (tag e) = e.vec := by
  change (entry Z tag _).vec = _;rw [select (b:=b) m]

theorem chosen (m : e ∈ Z) : (record k Z tag pick).pick (tag e) = pick e := by
  change pick (entry Z tag _) = _;rw [select (b:=b) m]

theorem inject (m : e ∈ Z) (n : z ∈ Z) (h : tag e = tag z) : e = z := by
  rw [← select (b:=b) m,h,select (b:=b) n]

end Labels

end
end FastLDMI.Ibis
