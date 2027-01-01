import FastLDMI.Basin.Room

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Basin
open Arms Polar Gale Coast Arms.TJ Shoal
open Dag TF Loom
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h q m : V → V} {B : Matrix V V K} {s t u H δ : Finset V}
    {f g x y : V → K} {A Y : Site V K} {P : List (Site V K)}
    {p : V} {l r : List V} {k n a j c : ℕ} {d : Axis V}
    {N : List (Block V K)} {o : Many.Extended.Reply V K}
    {F : TF.Book V K n} {j₀ : Fin n → V}
    {M L R : List (TF.Band (Fin a) V K)} {X : TF.Band (Fin a) V K}
    {v : Fin a → V → K} {u₀ : Fin a → Finset V}
    {C : Board (Fin a) K} {T : List (Fin a × Fin a)}
    {i i' : Fin a}

variable [DecidableEq K]


def place (p : V) (v : Fin a → V → K) := lift v (Star.unitVec K p) (0 : V → K)
def pad (u : Fin a → Finset V) := lift u ∅ ∅
def pair (x : Fin a × Fin a) := (seat x.1,seat x.2)

omit [DecidableEq K]
theorem inlet (e : Inlet h B v u₀ X) (p : V) :
    Inlet h B (place p v) (pad u₀) (band X) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro r
    obtain ⟨i,d,n⟩ := (via X _).mp r
    exact e.sep (strict.injective n ▸ d)
  · rw [band,card_image_of_injective _ strict.injective]
    exact e.dim
  · exact (at_seat _ _ _ _).trans e.base
  · intro j u
    obtain ⟨i,x,rfl⟩ := (via X _).mp u
    rw [place,at_seat];exact e.inside _ x
  · intro j u
    obtain ⟨i,x,rfl⟩ := (via X _).mp u
    rw [pad,at_seat];exact e.real _ x
  · intro t d r b
    obtain ⟨i,x,m⟩ := e.covers _ d _ b
    exact ⟨_,(via X _).mpr ⟨i,x,rfl⟩,by rwa [place,at_seat]⟩
  · intro j u t d a r b
    obtain ⟨i,x,rfl⟩ := (via X _).mp u
    rw [pad,at_seat] at a
    obtain ⟨k,g,u,c,q⟩ := e.up _ x _ d a _ b
    refine ⟨_,(via X _).mpr ⟨k,g,rfl⟩,strict.monotone u,by rwa [place,at_seat],?_⟩
    exact fun h => (at_seat _ _ _ _).trans (q (strict.injective h))
  intro j u r b
  obtain ⟨i,x,rfl⟩ := (via X _).mp u
  rw [place,at_seat] at b
  obtain ⟨k,g,u,c⟩ := e.down _ x _ b
  exact ⟨_,(via X _).mpr ⟨k,g,rfl⟩,strict.monotone u,by rwa [pad,at_seat]⟩

omit [Fintype V] [DecidableEq V] [Field K] in
theorem aligned (e : Aligned M) : Aligned (M.map band) := by
  rw [Aligned,List.pairwise_map]
  refine List.Pairwise.imp ?_ e
  intro X Y h i x j y
  obtain ⟨i,w,rfl⟩ := (full X _).mp x
  obtain ⟨j,z,rfl⟩ := (full Y _).mp y
  exact strict (h _ w _ z)

omit [Fintype V] [DecidableEq V] [Field K] in
theorem schedule (e : Schedule M T) : Schedule (M.map band) (T.map pair) := by
  refine ⟨?_,?_,?_⟩
  · intro x
    constructor
    · intro y
      obtain ⟨u,j,rfl⟩ := List.mem_map.mp y
      obtain ⟨X,g,h,u⟩ := (e.tags _).mp j
      exact ⟨_,List.mem_map_of_mem g,congrArg seat h,(via X _).mpr ⟨_,u,rfl⟩⟩
    rintro ⟨Y,j,h,w⟩
    obtain ⟨X,g,rfl⟩ := List.mem_map.mp j
    obtain ⟨i,k,z⟩ := (via X _).mp w
    exact List.mem_map.mpr ⟨_,e.has g k,Prod.ext h.symm z⟩
  · rw [List.pairwise_map]
    exact List.Pairwise.imp (fun h => strict h) e.sorted
  have h := e.small
  rw [Fintype.card_fin] at h
  rw [List.length_map,Fintype.card_fin];omega


end
end FastLDMI.Basin
