import LDMI.Leaves
import LDMI.Input

/-! Signed weights, public twists, and both sets of projected coordinates.
Additional dummy positions form an alternating block whose every even
principal restriction is regular. Empty solutions and failure are distinct. -/

open Finset Sum
open scoped symmDiff
namespace LDMI
namespace Reduction

abbrev Dummies (X Y : Type*) := (X ⊕ Y) ⊕ Fin 1
abbrev Main (E X Y : Type*) := (Side E X ⊕ Side E Y) ⊕ Dummies X Y
abbrev Vertex (E X Y B : Type*) := Main E X Y ⊕ (B ⊕ B)

variable {E X Y B K W : Type*} [DecidableEq E] [LinearOrder X] [LinearOrder Y] [DecidableEq B]
  [Fintype E] [Fintype X] [Fintype Y] [Fintype B]
  [Field K] [Field W] [LinearOrder W] [IsStrictOrderedRing W]

set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 1000

def partner : Main E X Y → Main E X Y
  | .inl (.inl (.inl (.inl e))) => .inl (.inr (.inl (.inl e)))
  | .inl (.inr (.inl (.inl e))) => .inl (.inl (.inl (.inl e)))
  | .inl (.inl (.inl (.inr x))) => .inr (.inl (.inl x))
  | .inl (.inr (.inl (.inr y))) => .inr (.inl (.inr y))
  | .inr (.inl (.inl x)) => .inl (.inl (.inl (.inr x)))
  | .inr (.inl (.inr y)) => .inl (.inr (.inl (.inr y)))
  | z => z

def mate : Vertex E X Y B → Vertex E X Y B := Sum.map partner Sum.swap

def selected (B : Type*) (u : Triple E X Y) : Finset (Vertex E X Y B) :=
  (((Side.pick u.1 u.2.1 ∅).disjSum (Side.pick u.1 u.2.2 ∅)).disjSum
    ((u.2.1.disjSum u.2.2).disjSum ∅)).disjSum ∅

def recover (G : Finset (Vertex E X Y B)) : Triple E X Y :=
  (G.toLeft.toLeft.toLeft.toLeft.toLeft,
   G.toLeft.toLeft.toLeft.toLeft.toRight,
   G.toLeft.toLeft.toRight.toLeft.toRight)

def key : Dummies X Y → ((X ⊕ₗ Y) ⊕ₗ Fin 1) :=
  fun i => toLex (Sum.map toLex id i)

theorem key_inj : Function.Injective (key (X := X) (Y := Y)) :=
  toLex.injective.comp (Sum.map_injective.mpr ⟨toLex.injective, Function.injective_id⟩)

def dummy (K : Type*) [Field K] (X Y : Type*) [LinearOrder X] [LinearOrder Y] :
    Mat (Dummies X Y) K := stair key

def extras (I : Input E X Y K W) : Finset (Fin 1) :=
  if (I.ul.card + I.ur.card) % 2 = 1 then univ else ∅

def required (B : Type*) (I : Input E X Y K W) : Finset (Vertex E X Y B) :=
  (((Side.pick ∅ ∅ I.ul).disjSum (Side.pick ∅ ∅ I.ur)).disjSum
    ((∅ : Finset (X ⊕ Y)).disjSum (extras I))).disjSum ∅

def frame (B : Type*) [Fintype B] (I : Input E X Y K W) : Frame (Vertex E X Y B) :=
  ⟨mate, selected B (univ,univ,univ), required B I,
    (∅ : Finset (Main E X Y)).disjSum (univ.disjSum ∅)⟩

def endpoint (I : Input E X Y K W) : Vertex E X Y B → W
  | .inl (.inl (.inl (.inl (.inl e)))) => I.price e
  | .inl (.inl (.inr (.inl (.inl e)))) => I.price e
  | _ => 0

def zeroBlock (B K : Type*) [Zero K] : Mat (B ⊕ B) K := fun _ _ => 0

def reduce (B : Type*) [Fintype B] (I : Input E X Y K W) : Problem (Vertex E X Y B) K W where
  f := frame B I
  M := blocks (blocks (blocks (Side.mat I.left I.ul) (Side.mat I.right I.ur))
    (dummy K X Y)) (zeroBlock B K)
  c := endpoint I

variable (B) (I : Input E X Y K W)

theorem inv : Function.Involutive (mate (E := E) (X := X) (Y := Y) (B := B)) := by
  rintro (((((_|_)|_)|((_|_)|_))|((_|_)|_))|(_|_)) <;> rfl

theorem paired (u : Triple E X Y) : Paired mate (selected B u) := by
  refine ⟨?_, fun i _ => inv B i, ?_⟩
  · rintro (((((_|_)|_)|((_|_)|_))|((_|_)|_))|(_|_)) <;>
      simp [selected,Side.pick,mate,partner]
  · rintro (((((_|_)|_)|((_|_)|_))|((_|_)|_))|(_|_)) <;>
      simp [selected,Side.pick,mate,partner]

theorem frame_ok : (frame B I).Ok := by
  refine ⟨inv B, paired .., ?_, ?_, ?_⟩
  · rw [disjoint_left]
    rintro (((((_|_)|_)|((_|_)|_))|((_|_)|_))|(_|_)) <;>
      simp [frame,selected,Side.pick,required]
  · rw [disjoint_left]
    intro i hi
    rw [Frame.aux,mem_union,mem_image] at hi
    rcases hi with hi | ⟨j,hj,rfl⟩
    · cases i <;> simp_all [frame,selected,required]
    · cases j <;> simp_all [frame,selected,required,mate]
  · rw [disjoint_right]
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    rcases j with _|(_|_) <;> simp_all [frame,mate]

theorem zero_alt : Alt (zeroBlock B K) :=
  ⟨fun _ => rfl,fun _ _ => by simp [zeroBlock]⟩

theorem good (h : I.Good) : (reduce B I).Good := by
  refine ⟨frame_ok B I,?_,?_⟩
  · exact (((Side.alt h.1 _).blocks (Side.alt h.2 _)).blocks (alt_stair _)).blocks (zero_alt B)
  · rintro (((((_|_)|_)|((_|_)|_))|((_|_)|_))|(_|_)) _ <;>
      simp [reduce,endpoint,Input.price_nn]

theorem choice (u : Triple E X Y) : (reduce B I).Choice (selected B u) := by
  refine ⟨?_,paired B u⟩
  rintro (((((_|_)|_)|((_|_)|_))|((_|_)|_))|(_|_)) <;>
    simp [reduce,frame,selected,Side.pick]

theorem cover {G : Finset (Vertex E X Y B)} (c : (reduce B I).Choice G) :
    selected B (recover G) = G := by
  have sub : G ⊆ selected B (univ,univ,univ) := c.1
  have he (i) : mate i ∈ G ↔ i ∈ G :=
    ⟨fun hi => inv B i ▸ c.2.mem hi, fun hi => c.2.mem hi⟩
  ext i
  rcases i with (((((e|x)|e)|((e|y)|e))|((x|y)|z))|(b|b)) <;>
    simp only [selected,recover,Side.pick,inl_mem_disjSum,inr_mem_disjSum,mem_toLeft,mem_toRight,
      notMem_empty]
  all_goals try first | exact he _ | exact (he _).symm | exact Iff.rfl
  all_goals simp only [false_iff]; intro hi; have := sub hi; simp [selected,Side.pick] at this

theorem amount (u : Triple E X Y) :
    (reduce B I).cost (selected B u) =
      (∑ i ∈ u.1, I.price i) + ∑ i ∈ u.1, I.price i := by
  simp [Problem.cost, reduce, selected, Side.pick, sum_disjSum, endpoint]

end Reduction
end LDMI
