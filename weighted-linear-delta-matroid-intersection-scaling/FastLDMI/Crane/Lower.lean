import FastLDMI.Crane.Pull

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Crane
open Global.Finder Arms Polar Star
noncomputable section
variable {U K : Type} [Fintype U] [DecidableEq U] [Field K]
    {S : Slots U} {h i j k p : U} {B : Matrix U U K} {f g x : U → K} {q : U → ℤ} {a : ℤ}
    {w : Heavy.Problem S B f h q a} {d e : Finset U} {l : List U}
variable {r : Fin l.length → U} {t : Plan S h l r} {y z : Fin l.length} {u v : Finset (V l)}


def Below (S : Slots U) (h j i : U) : Prop :=
  S.hub j = S.hub i ∧ (way S h).level j ≤ (way S h).level i ∧ (S.hub j = h → j = i)
instance : Decidable (Below S h j i) := by unfold Below; infer_instance

def down (S : Slots U) (h : U) (d : Finset U) :=
  univ.filter fun j => S.hub j ≠ j ∧ ∃ i ∈ d, Below S h j i

def encode (S : Slots U) (h : U) (l : List U) (d : Finset U) := sets S l (down S h d)

@[simp] theorem down_mem : j ∈ down S h d ↔ S.hub j ≠ j ∧ ∃ i ∈ d, Below S h j i := by
  simp [down]

theorem only_down (S : Slots U) (h : U) (d : Finset U) :
    Only S (down S h d) := fun _ m => (down_mem.mp m).1

theorem descend (h : U) (b : S.Allowed d) (m : i ∈ d) : i ∈ down S h d :=
  down_mem.mpr ⟨only b i m,i,m,rfl,le_rfl,fun _ => rfl⟩

theorem major_down (b : S.Allowed d) (m : S.hub i = h) :
    i ∈ down S h d ↔ i ∈ d := by
  refine ⟨fun v => ?_,descend _ b⟩
  obtain ⟨_,j,y,_,_,k⟩ := down_mem.mp v
  exact (k m).symm ▸ y

theorem prefix_height (h : U) (b : S.Allowed d) (m : i ∈ d) :
    i ∈ (way S h).top (down S h d) := by
  refine Track.mem_top.mpr ⟨descend h b m,fun j n e => ?_⟩
  obtain ⟨_,y,a',z,p,_⟩ := down_mem.mp n
  rw [distinguish (z.symm.trans e) b a' m] at p
  exact p

include w
theorem initial (b : S.Allowed d) : (way S h).Prefix (down S h d) := by
  constructor
  · intro i m j n e z
    change S.hub i = S.hub j at e
    obtain ⟨pi,x,x₁,x₂,_,x₃⟩ := down_mem.mp m
    obtain ⟨pj,y,y₁,y₂,_,y₃⟩ := down_mem.mp n
    by_cases u : S.hub i = h
    · exact (x₃ u).trans ((distinguish (x₂.symm.trans (e.trans y₂)) b x₁ y₁).trans
        (y₃ (e.symm.trans u)).symm)
    exact by_level (w:=w) u pi pj e z
  intro i m v
  have hi := level_pos.mp v
  obtain ⟨j,e,a'⟩ := predecessor (w:=w) hi
  have t := possible hi e a'
  have pos := hi.2
  obtain ⟨_,x,y,u,r,_⟩ := down_mem.mp m
  refine ⟨j,down_mem.mpr ⟨fun n => ?_,x,y,e.symm.trans u,?_,?_⟩,t⟩
  · have g := (tall (w:=w) _).mpr n
    omega
  · exact le_trans (by rw [t.2]; omega) r
  exact fun E => (hi.1 (e.trans E)).elim

theorem restore (b : S.Allowed d) : (way S h).top (down S h d) = d := by
  ext i
  refine ⟨fun n => ?_,prefix_height h b⟩
  obtain ⟨_,j,m,g,_,_⟩ := down_mem.mp (Track.mem_top.mp n).1
  have v := (initial (w:=w) b).top_unique n (prefix_height _ b m) g
  exact v.symm ▸ m

theorem closure (b : Only S d) (c : (way S h).Prefix d) :
    down S h ((way S h).top d) = d := by
  ext i
  constructor
  · intro m
    obtain ⟨p,j,y,g,u,r⟩ := down_mem.mp m
    have v := (Track.mem_top.mp y).1
    by_cases e : S.hub i = h
    · exact (r e).symm ▸ v
    obtain ⟨k,a',d',n⟩ := c.reach v _ u
    have z := by_level (w:=w) e p (b _ a') (g.trans d'.symm) n.symm
    exact z.symm ▸ a'
  intro m
  obtain ⟨j,n,e⟩ := Track.top_exists m (way S h)
  have z := Track.mem_top.mp n
  refine down_mem.mpr ⟨b i m,j,n,e.symm,z.2 _ m e.symm,fun k => ?_⟩
  exact c.unique _ m _ z.1 e.symm ((flat k).trans (flat (i:=j) (show S.hub j = h from
    Eq.trans (show S.hub j = S.hub i from e) k)).symm)

end
end FastLDMI.Crane
